import Gpt.FlatDomainSobArc

/-!
The weight and the positive-part cutoff have the slope formulas of
the mass-moment calculation. On the zero set the ordinary derivative
selected by fderiv vanishes by the local minimum principle.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter Sections Sections.Family Variational Real
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → ℝ} {d N : ℕ} {e : Fin d → E} {f : Family}
    {B z : ℝ} {p : Partition B N} {x : E}

lemma eta_diff (h : DifferentiableAt ℝ (p.δ ∘ r) x) :
    HasFDerivAt (eta p ∘ r)
    ((Real.cosh (3*p.δ (r x)/2)*(3/2)) • fderiv ℝ (p.δ ∘ r) x) x := by
  have hh (t : ℝ) : HasDerivAt (fun y : ℝ => Real.sinh (3*y/2))
      (Real.cosh (3*t/2)*(3/2)) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul 3).div_const 2).sinh
  exact (hh _).comp_hasFDerivAt x h.hasFDerivAt

lemma chi_diff {φ : E → ℝ} (h : DifferentiableAt ℝ φ x) (hx : φ x^2 < z)
    (hz : 0 < z) :
    HasFDerivAt (fun y => max (1-φ y^2/z) 0)
      ((-(2*φ x)/z) • fderiv ℝ φ x) x := by
  have hh (t : ℝ) : HasDerivAt (fun u : ℝ => 1-u^2/z) (-(2*t)/z) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const z).const_sub 1 using 1
    norm_num [neg_div]
  have hp : 0 < 1-φ x^2/z := sub_pos.mpr ((div_lt_one hz).mpr hx)
  have hc : ContinuousAt (fun y => 1-φ y^2/z) x :=
    continuousAt_const.sub ((h.continuousAt.pow 2).div_const _)
  refine ((hh _).comp_hasFDerivAt x h.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (lt_mem_nhds hp)] with y hy
  exact max_eq_left hy.le

lemma scale_sum {φ g : E → ℝ} {a : ℝ}
    (h : HasFDerivAt φ (a • fderiv ℝ g x) x) (e : Fin d → E) :
    (∑ i, D (e i) φ x^2) = a^2*(∑ i, D (e i) g x^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [D,h.fderiv]
  exact mul_pow a (D (e i) g x) 2

variable [MeasurableSpace E] {μ : Measure E}

namespace Reciprocal
variable (c : Reciprocal μ e f r)
include c

theorem eta_slope (p : Partition f.B N) :
    ∀ᵐ x ∂μ, ∑ i, D (e i) (eta p ∘ r) x ^ 2 = slopeEta f p (r x) := by
  filter_upwards [c.delta p] with x hx
  rw [scale_sum (eta_diff hx.1) e,hx.2,mul_pow,Real.cosh_sq']
  change (1+Real.sinh (3*p.δ (r x)/2)^2)*(3/2)^2 * (f.u (r x)^2)⁻¹ =
    (9/4)*(1+Real.sinh (3*p.δ (r x)/2)^2)/f.u (r x)^2
  ring

theorem chi_slope (p : Partition f.B N) (hz : 0 < z) :
    ∀ᵐ x ∂μ, ∑ i, D (e i) ((χ z ∘ axis p) ∘ r) x ^ 2 = slopeChi f p z (r x) := by
  filter_upwards [c.delta p,c.eta_slope p] with x hx he
  let R := (χ z ∘ axis p) ∘ r
  by_cases hy : (axis p (r x):ℝ) < z
  · have hh := chi_diff (eta_diff hx.1).differentiableAt hy hz
    change HasFDerivAt R ((-(2*(eta p ∘ r) x)/z) • fderiv ℝ (eta p ∘ r) x) x at hh
    change (∑ i, D (e i) R x^2) = _
    rw [scale_sum hh e,he,slopeChi,kernel,
      indicator_of_mem (show axis p (r x) ∈ {y : ℝ≥0 | (y:ℝ) < z} from hy),slopeEta]
    rw [show (axis p (r x) : ℝ) = ((eta p ∘ r) x)^2 from rfl]
    ring
  · have hh : R x = 0 := max_eq_right (sub_nonpos.mpr
      ((le_div_iff₀ hz).mpr (by rw [one_mul]; exact le_of_not_gt hy)))
    have hm : IsLocalMin R x := Eventually.of_forall fun y => hh.le.trans (le_max_right _ _)
    change (∑ i, D (e i) R x^2) = _
    rw [slopeChi,kernel,indicator_of_notMem
      (show axis p (r x) ∉ {y : ℝ≥0 | (y:ℝ) < z} from hy)]
    simp [D,hm.fderiv_eq_zero]

end Reciprocal
end FlatContainers.Sob
