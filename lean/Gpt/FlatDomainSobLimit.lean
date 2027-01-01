import Gpt.FlatDomainSobMult

/-!
Strong convergence of L² multipliers under a uniform bound and actual
almost-everywhere convergence. The domain can have infinite measure.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {C : ℝ} {φ : E → ℝ}
    {𝕜 : Type*} [RCLike 𝕜]

lemma Bound.limit {A : ℕ → E → ℝ} (ha : ∀ m, Bound μ C (A m))
    (h : Bound μ C φ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun m => A m x) atTop (𝓝 (φ x))) (u : Wave 𝕜 μ) :
    Tendsto (fun m => (ha m).mul 𝕜 u) atTop (𝓝 (h.mul 𝕜 u)) := by
  let v (m : ℕ) := (ha m).mul 𝕜 u - h.mul 𝕜 u
  have he (m : ℕ) : ∀ᵐ x ∂μ, v m x = (A m x - φ x) • u x := by
    filter_upwards [Lp.coeFn_sub ((ha m).mul 𝕜 u) (h.mul 𝕜 u),(ha m).act u,h.act u]
      with x hx h₁ h₂
    unfold v
    rw [hx,Pi.sub_apply,h₁,h₂,sub_smul]
  have hi : Integrable (fun x => ‖u x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hlim : Tendsto (fun m => ∫ x, ‖v m x‖^2 ∂μ) atTop (𝓝 (∫ _ : E, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (2*C)^2 * ‖u x‖^2)
      (fun m => ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v m))).mp
        (Lp.memLp (v m))).aestronglyMeasurable) (hi.const_mul _)
    · intro m
      filter_upwards [he m,(ha m).size,h.size] with x hx h₁ h₂
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hx,norm_smul,Real.norm_eq_abs,mul_pow]
      have ht : |A m x - φ x| ≤ 2*C :=
        (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add h₁ h₂)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 2) (sq_nonneg _)
    · filter_upwards [hl,ae_all_iff.mpr he] with x hx he'
      simp only [he']
      simpa only [sub_self,zero_smul,norm_zero,pow_two,zero_mul]
        using ((hx.sub (tendsto_const_nhds (x := φ x))).smul
          (tendsto_const_nhds (x := u x))).norm.pow 2
  simp only [← wave_norm,integral_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hlim.sqrt

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    {d : ℕ} {e : Fin d → E} {U V : Set E} {ψ : Fin d → E → ℝ}

namespace Scheme
variable (s : Scheme μ e U V φ ψ)

lemma uniform (m : ℕ) : Bound μ s.C (s.F m) :=
  ⟨(s.smooth m).continuous.aestronglyMeasurable,Eventually.of_forall (s.bound m)⟩

lemma uniform_D (m : ℕ) (i : Fin d) : Bound μ s.C (D (e i) (s.F m)) :=
  ⟨(continuous_D (s.smooth m) _).aestronglyMeasurable,Eventually.of_forall (s.slope m i)⟩

lemma bounded : Bound μ s.C φ := Bound.of_limit s.uniform s.value

lemma bounded_D (i : Fin d) : Bound μ s.C (ψ i) :=
  Bound.of_limit (fun m => s.uniform_D m i) (s.derivative i)

end Scheme
end FlatContainers.Sob
