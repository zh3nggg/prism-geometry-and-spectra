import Gpt.FlatDomainSobIMS

/-!
For a multiplier localized to one measurable piece the product rule
identifies both its L² mass and its energy with the corresponding
integrals on that piece. The sharp first-eigenvalue input can therefore
be applied to each actual subdomain separately.
-/
noncomputable section
namespace FlatContainers.Sob.Scheme
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {e : Fin d → E} {U V A : Set E} {φ : E → ℝ} {ψ : Fin d → E → ℝ}

lemma point (s : Scheme μ e U V φ ψ) (u : H10 𝕜 μ e U) :
    ⇑(s.restrict 𝕜 u).val =ᵐ[μ] fun x => φ x • u.val x :=
  s.bounded.act _

lemma localNorm (s : Scheme μ e U U φ ψ) (ha : MeasurableSet A)
    (t : Scheme μ e U V (A.indicator φ) (fun i => A.indicator (ψ i)))
    (u : H10 𝕜 μ e U) :
    ‖(t.restrict 𝕜 u).val‖^2 = ∫ x in A, ‖(s.restrict 𝕜 u).val x‖^2 ∂μ := by
  rw [wave_norm,← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards [t.point u,s.point u] with x hx hy
  by_cases h : x ∈ A <;> simp [hx,hy,h]

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

lemma point_grad (s : Scheme μ e U V φ ψ) (u : H10 𝕜 μ e U) (i : Fin d) :
    ⇑(grad 𝕜 μ e V (s.restrict 𝕜 u) i) =ᵐ[μ]
      fun x => φ x • grad 𝕜 μ e U u i x + ψ i x • u.val x := by
  rw [s.product]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [s.bounded.act (grad 𝕜 μ e U u i),(s.bounded_D i).act u.val]
    with x hx hy
  rw [Pi.add_apply,hx,hy]

lemma localEnergy (s : Scheme μ e U U φ ψ) (ha : MeasurableSet A)
    (t : Scheme μ e U V (A.indicator φ) (fun i => A.indicator (ψ i)))
    (u : H10 𝕜 μ e U) :
    ‖grad 𝕜 μ e V (t.restrict 𝕜 u)‖^2 =
      ∑ i, ∫ x in A, ‖grad 𝕜 μ e U (s.restrict 𝕜 u) i x‖^2 ∂μ := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [wave_norm,← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards [t.point_grad u i,s.point_grad u i] with x hx hy
  by_cases h : x ∈ A <;> simp [hx,hy,h]

end FlatContainers.Sob.Scheme
