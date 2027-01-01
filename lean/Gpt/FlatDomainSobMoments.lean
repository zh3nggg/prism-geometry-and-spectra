import Gpt.FlatDomainSobIMS
import Gpt.FlatDomainPush

/-!
Physical mass disintegration is a single measure equality before choosing
a partition or threshold. It gives the mass and the two moments. The
derivative terms require only the pointwise squared slope on the plane.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter Sections Sections.Family Variational
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} {u : Wave 𝕜 μ}
    {φ : E → ℝ} {ψ : Fin d → E → ℝ} {C z : ℝ} {f : Family}
    {p : Partition f.B N} {n : ℝ → ℝ} {r : E → ℝ}

def eta {B : ℝ} (p : Partition B N) (s : ℝ) := Real.sinh (3*p.δ s/2)

def slopeEta (f : Family) (p : Partition f.B N) (s : ℝ) :=
  (9/4)*(1+(axis p s:ℝ))/f.u s^2

def kernel (z : ℝ) (y : ℝ≥0) : ℝ :=
  {y : ℝ≥0 | (y:ℝ) < z}.indicator (fun y => (4/z^2) * (y:ℝ) * (1+(y:ℝ))) y

def slopeChi (f : Family) (p : Partition f.B N) (z : ℝ) (s : ℝ) :=
  (9/4)*kernel z (axis p s)/f.u s^2

lemma kernel_meas (z : ℝ) : Measurable (kernel z) :=
  Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)

lemma kernel_integral (ν : Measure ℝ≥0) (z : ℝ) :
    derivative ν z = ∫ y, kernel z y ∂ν := by
  unfold derivative kernel
  rw [integral_indicator (measurableSet_lt (by fun_prop) measurable_const)]

structure Slice (f : Family) (r : E → ℝ) (u : Wave 𝕜 μ) (n : ℝ → ℝ) : Prop where
  chart : Measurable r
  meas : Measurable n
  pos : ∀ s, 0 ≤ n s
  identity : (μ.withDensity fun x => ENNReal.ofReal (‖u x‖^2)).map r =
    f.base.withDensity fun s => ENNReal.ofReal (n s)

namespace Slice
variable (h : Slice f r u n)
include h

lemma apply {v : ℝ → ℝ} (hv : Measurable v) :
    (∫ x, v (r x) * ‖u x‖^2 ∂μ) = ∫ s, n s * v s ∂f.base := by
  have hm : Measurable (fun x => ‖u x‖^2) :=
    (Lp.stronglyMeasurable u).measurable.norm.pow_const _
  have he := congrArg (fun ν : Measure ℝ => ∫ s, v s ∂ν) h.identity
  simp only [integral_map h.chart.aemeasurable hv.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (h.pos _),smul_eq_mul] at he
  rw [← he]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

lemma total : (∫ s, n s ∂f.base) = ‖u‖^2 := by
  rw [wave_norm]
  simpa only [one_mul,mul_one] using (h.apply (measurable_const (a := (1:ℝ)))).symm

lemma power {v : ℝ → ℝ} (hv : Measurable v)
    (b : Bound μ C (v ∘ r)) :
    ‖b.mul 𝕜 u‖^2 = ∫ s, n s * v s^2 ∂f.base := by
  rw [wave_norm,← h.apply (hv.pow_const 2)]
  apply integral_congr_ae
  filter_upwards [b.act u] with x hx
  rw [hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Function.comp_apply]

lemma weighted (b : Bound μ C (eta p ∘ r)) :
    (∫ s, damp p n s ∂f.base) = ‖b.mul 𝕜 u‖^2 := by
  have hv : Measurable (eta p) := by
    have hc := p.continuous
    unfold eta
    fun_prop
  exact (h.power hv b).symm

lemma second (b : Bound μ C ((χ z ∘ axis p) ∘ r)) :
    moment (f.push p n) z 2 = ‖b.mul 𝕜 u‖^2 := by
  have hv : Measurable (χ z) := by unfold χ; fun_prop
  rw [moment,push_eval p h.meas h.pos (hv.pow_const 2)]
  exact (h.power (hv.comp (axis_meas p)) b).symm

lemma fourth (b : Bound μ C ((χ z ∘ axis p) ∘ r)) :
    moment (f.push p n) z 4 = ‖b.mul 𝕜 (b.mul 𝕜 u)‖^2 := by
  have hv : Measurable (χ z) := by unfold χ; fun_prop
  have hv' : Measurable (fun s => χ z (axis p s)) := hv.comp (axis_meas p)
  rw [moment,push_eval p h.meas h.pos (hv.pow_const 4),wave_norm,← h.apply (hv'.pow_const 4)]
  apply integral_congr_ae
  filter_upwards [b.act (b.mul 𝕜 u),b.act u] with x hx hy
  rw [hx,hy,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
  simp only [Function.comp_apply]
  ring

lemma slope {v : ℝ → ℝ} (hv : Measurable v)
    (hb : ∀ᵐ x ∂μ, ∑ i, ψ i x^2 = v (r x)) :
    cost ψ u = ∫ s, n s * v s ∂f.base := by
  rw [cost,← h.apply hv]
  apply integral_congr_ae
  filter_upwards [hb] with x hx
  rw [hx]

lemma eta_cost (hb : ∀ᵐ x ∂μ, ∑ i, ψ i x^2 = slopeEta f p (r x)) :
    cost ψ u = ∫ s, f.cost n s * (1+(axis p s:ℝ)) ∂f.base := by
  have hm : Measurable (slopeEta f p) := by
    have ha := axis_meas p
    have hf := f.measurable
    unfold slopeEta
    fun_prop
  rw [h.slope hm hb]
  apply integral_congr_ae
  filter_upwards with s
  unfold slopeEta Family.cost
  ring

lemma chi_cost {q : ℝ → ℝ} (ht : f.Test n q)
    (hb : ∀ᵐ x ∂μ, ∑ i, ψ i x^2 = slopeChi f p z (r x)) :
    cost ψ u = derivative (f.push p (f.cost n)) z := by
  have hm : Measurable (slopeChi f p z) :=
    (measurable_const.mul ((kernel_meas z).comp (axis_meas p))).div (f.measurable.pow_const _)
  rw [h.slope hm hb,kernel_integral,push_eval p ht.measurable_cost ht.cost_pos (kernel_meas z)]
  apply integral_congr_ae
  filter_upwards with s
  unfold slopeChi Family.cost
  ring

end Slice
end FlatContainers.Sob
