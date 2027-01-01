import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

/-!
A smooth positive part with derivative in the unit interval. The
dead interval at the origin puts the closed support strictly inside
the positive nodal set after composition with a compact test.
-/
noncomputable section
namespace FlatContainers.PlaneCore.Positive
open Real MeasureTheory Set intervalIntegral
open scoped ContDiff

def slope (d x : ℝ) := smoothTransition ((x-d)/d)
def ramp (d x : ℝ) := ∫ t in (0:ℝ)..x, slope d t

variable {d x : ℝ}

lemma slope_smooth (d : ℝ) : ContDiff ℝ ∞ (slope d) := by
  unfold slope
  fun_prop

lemma derivative (d x : ℝ) : HasDerivAt (ramp d) (slope d x) x := by
  have hc := (slope_smooth d).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma smooth (d : ℝ) : ContDiff ℝ ∞ (ramp d) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun x => (derivative d x).differentiableAt,?_⟩
  rw [show deriv (ramp d) = slope d from funext (fun x => (derivative d x).deriv)]
  exact slope_smooth d

lemma limits (d x : ℝ) : slope d x ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

lemma flat (hd : 0 < d) (hx : x ≤ d) : slope d x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le)

lemma dead (hd : 0 < d) (hx : x ≤ d) : ramp d x = 0 := by
  have hh : EqOn (slope d) (fun _ => 0) (uIcc 0 x) :=
    fun t ht => flat hd (ht.2.trans (max_le hd.le hx))
  rw [ramp,intervalIntegral.integral_congr hh]
  simp

lemma nonnegative (hd : 0 < d) (x : ℝ) : 0 ≤ ramp d x := by
  rcases le_total x d with hx|hx
  · exact (dead hd hx).ge
  exact intervalIntegral.integral_nonneg_of_forall (hd.le.trans hx)
    (fun t => (limits d t).1)

lemma lower (hd : 0 < d) (x : ℝ) : max x 0 ≤ ramp d x + 2*d := by
  have hn := nonnegative hd x
  apply max_le _ (by linarith)
  rcases le_total x (2*d) with hx|hx
  · linarith
  have hw : EqOn (slope d) (fun _ => 1) (uIcc (2*d) x) := by
    rw [uIcc_of_le hx]
    intro t ht
    apply smoothTransition.one_of_one_le
    rw [le_div_iff₀ hd]
    linarith only [ht.1]
  have hc := (slope_smooth d).continuous
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) 0 (2*d)) (hc.intervalIntegrable _ x)
  rw [intervalIntegral.integral_congr hw,intervalIntegral.integral_const,
    smul_eq_mul,mul_one] at hh
  change ramp d (2*d) + (x-2*d) = ramp d x at hh
  linarith only [hh,nonnegative hd (2*d)]

lemma square (hd : 0 < d) (x : ℝ) :
    max x 0 ^ 2 ≤ ramp d x ^ 2 + 4*d*max x 0 := by
  linarith only [mul_le_mul_of_nonneg_left (lower hd x) (le_max_right x 0),
    sq_nonneg (max x 0-ramp d x)]

end FlatContainers.PlaneCore.Positive

