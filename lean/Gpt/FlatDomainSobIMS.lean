import Gpt.FlatDomainSobProduct
import Mathlib.Tactic.Ring

/-!
The IMS product identity before using any eigenvalue equation. It is
valid for an arbitrary vector in the zero-boundary domain and for both
real and complex coefficients. The cost is an actual scalar integral.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {U V : Set E}
    {φ χ : E → ℝ} {ψ : Fin d → E → ℝ} {C : ℝ}

lemma Bound.polar (h : Bound μ C φ) (k : Bound μ C χ) (x y : Wave 𝕜 μ) :
    ‖h.mul 𝕜 x + k.mul 𝕜 y‖^2 = RCLike.re
      ⟪x,h.mul 𝕜 (h.mul 𝕜 x + k.mul 𝕜 y) + k.mul 𝕜 (h.mul 𝕜 y)⟫_𝕜 +
      ‖k.mul 𝕜 y‖^2 := by
  rw [k.commute h,inner_add_right,← h.self,← h.self,inner_add_right,
    norm_add_sq (𝕜 := 𝕜),map_add,map_add,inner_self_eq_norm_sq]
  ring

def cost (ψ : Fin d → E → ℝ) (u : Wave 𝕜 μ) :=
  ∫ x, (∑ i, ψ i x ^ 2) * ‖u x‖^2 ∂μ

lemma cost_eq (k : ∀ i, Bound μ C (ψ i)) (u : Wave 𝕜 μ) :
    cost ψ u = ∑ i, ‖(k i).mul 𝕜 u‖^2 := by
  have hi (i : Fin d) : Integrable (fun x => ‖(k i).mul 𝕜 u x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  unfold cost
  simp only [wave_norm]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => (k i).act u)] with x hx
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hx i,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] {e : Fin d → E}

namespace Scheme
variable (s : Scheme μ e U V φ ψ)

def ret (h : V ⊆ U) (𝕜 : Type*) [RCLike 𝕜] : H10 𝕜 μ e U →ₗ[𝕜] H10 𝕜 μ e U :=
  (Submodule.inclusion (H10_mono h)).comp (s.restrict 𝕜)

def twice (h : V ⊆ U) (𝕜 : Type*) [RCLike 𝕜] : H10 𝕜 μ e U →ₗ[𝕜] H10 𝕜 μ e U :=
  (s.ret h 𝕜).comp (s.ret h 𝕜)

lemma overlap (h : V ⊆ U) (u : H10 𝕜 μ e U) :
    RCLike.re ⟪u.val,(s.twice h 𝕜 u).val⟫_𝕜 = ‖(s.restrict 𝕜 u).val‖^2 := by
  change RCLike.re ⟪u.val,s.bounded.mul 𝕜 (s.bounded.mul 𝕜 u.val)⟫_𝕜 = _
  rw [← s.bounded.self,inner_self_eq_norm_sq]
  rfl

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

lemma ret_grad (h : V ⊆ U) (u : H10 𝕜 μ e U) (i : Fin d) :
    grad 𝕜 μ e U (s.ret h 𝕜 u) i =
      s.bounded.mul 𝕜 (grad 𝕜 μ e U u i) + (s.bounded_D i).mul 𝕜 u.val := by
  have he : grad 𝕜 μ e U (s.ret h 𝕜 u) = grad 𝕜 μ e V (s.restrict 𝕜 u) :=
    grad_restrict h _
  rw [he,s.product]

theorem ims (h : V ⊆ U) (u : H10 𝕜 μ e U) :
    ‖grad 𝕜 μ e V (s.restrict 𝕜 u)‖^2 =
      RCLike.re ⟪grad 𝕜 μ e U u,grad 𝕜 μ e U (s.twice h 𝕜 u)⟫_𝕜 + cost ψ u.val := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.inner_apply,map_sum,cost_eq s.bounded_D,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.product,twice,LinearMap.comp_apply,s.ret_grad,s.ret_grad]
  exact s.bounded.polar (s.bounded_D i) _ _

end Scheme
end FlatContainers.Sob
#print axioms FlatContainers.Sob.Scheme.ims
