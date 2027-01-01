import Gpt.FlatDomainSobScheme
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Real-valued multipliers act by bounded self-adjoint maps on real and
complex L². All claims about representatives are almost everywhere.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {C : ℝ} {φ χ : E → ℝ}
    {𝕜 : Type*} [RCLike 𝕜]

structure Bound (μ : Measure E) (C : ℝ) (φ : E → ℝ) : Prop where
  meas : AEStronglyMeasurable φ μ
  size : ∀ᵐ x ∂μ, |φ x| ≤ C

namespace Bound

lemma of_limit {A : ℕ → E → ℝ} (ha : ∀ m, Bound μ C (A m))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun m => A m x) atTop (𝓝 (φ x))) : Bound μ C φ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun m => (ha m).meas) hl,?_⟩
  filter_upwards [hl,ae_all_iff.mpr (fun m => (ha m).size)] with x hx hb
  exact le_of_tendsto hx.abs (Eventually.of_forall hb)

variable (h : Bound μ C φ)
include h

lemma mem (u : Wave 𝕜 μ) : MemLp (fun x => φ x • u x) 2 μ := by
  refine ((Lp.memLp u).const_smul C).of_le (h.meas.smul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [h.size] with x hx
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (norm_nonneg _)

def lin (𝕜 : Type*) [RCLike 𝕜] : Wave 𝕜 μ →ₗ[𝕜] Wave 𝕜 μ where
  toFun u := (h.mem u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (h.mem (u+v)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [Lp.coeFn_add u v,(h.mem u).coeFn_toLp,(h.mem v).coeFn_toLp]
      with x hx hu hv
    rw [hx,Pi.add_apply,Pi.add_apply,hu,hv,smul_add]
  map_smul' c u := by
    apply Lp.ext
    refine (h.mem (c • u)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [Lp.coeFn_smul c u,(h.mem u).coeFn_toLp] with x hx hu
    rw [hx,Pi.smul_apply,Pi.smul_apply,hu,smul_comm]
    rfl

lemma le (u : Wave 𝕜 μ) : ‖h.lin 𝕜 u‖ ≤ C*‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(h.mem u).coeFn_toLp,h.size] with x hx hb
  change ‖(h.mem u).toLp _ x‖ ≤ _
  rw [hx,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

def mul (𝕜 : Type*) [RCLike 𝕜] : Wave 𝕜 μ →L[𝕜] Wave 𝕜 μ :=
  (h.lin 𝕜).mkContinuous C h.le

lemma act (u : Wave 𝕜 μ) : ⇑(h.mul 𝕜 u) =ᵐ[μ] fun x => φ x • u x :=
  (h.mem u).coeFn_toLp

lemma self (u v : Wave 𝕜 μ) :
    ⟪h.mul 𝕜 u,v⟫_𝕜 = ⟪u,h.mul 𝕜 v⟫_𝕜 := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.act u,h.act v] with x hu hv
  rw [hu,hv,inner_smul_left_eq_smul,inner_smul_right_eq_smul]

lemma commute {B : ℝ} (g : Bound μ B χ) (u : Wave 𝕜 μ) :
    h.mul 𝕜 (g.mul 𝕜 u) = g.mul 𝕜 (h.mul 𝕜 u) := by
  apply Lp.ext
  filter_upwards [h.act (g.mul 𝕜 u),g.act (h.mul 𝕜 u),h.act u,g.act u]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,smul_comm]

end Bound

lemma wave_norm (u : Wave 𝕜 μ) : ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜),L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := 𝕜) u u)]
  simp only [inner_self_eq_norm_sq]

end FlatContainers.Sob
