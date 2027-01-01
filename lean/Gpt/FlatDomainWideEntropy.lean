import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-!
Sharp integral coefficient for the discrete entropy correction.
The identity at zero is exact. A single telescoping error controls
the discretization even if the last interval has fractional length.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real Set Finset

def peak := Real.exp (-1)
def rise (x : ℝ) := negMulLog (min x peak)
def primitive (x : ℝ) := x^2/4+x*negMulLog x/2

variable {x y z u v : ℝ}

lemma peak_pos : 0 < peak := Real.exp_pos _

lemma peak_lt : peak ≤ 3/8 := by
  rw [peak,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.exp_one_gt_d9]

lemma top_line (hx : 0 < x) (hy : 0 ≤ y) :
    negMulLog y ≤ negMulLog x + (x-y)*(1+log x) := by
  have ht := mul_le_mul_of_nonneg_left (negMulLog_le_one_sub_self (div_nonneg hy hx.le)) hx.le
  have hh := negMulLog_mul x (y/x)
  rw [mul_div_cancel₀ _ hx.ne'] at hh
  rw [hh]
  refine (add_le_add le_rfl ht).trans_eq ?_
  unfold negMulLog
  field_simp
  ring

lemma rising (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ peak) :
    negMulLog x ≤ negMulLog y := by
  rcases (hx.trans hxy).eq_or_lt with h|h
  · rw [← h,le_antisymm (hxy.trans h.ge) hx]
  have hl := Real.log_le_log h hy
  rw [peak,Real.log_exp] at hl
  exact (top_line h hx).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (by linarith only [hl])))

lemma falling (hx : peak ≤ x) (hxy : x ≤ y) :
    negMulLog y ≤ negMulLog x := by
  have hl := Real.log_le_log peak_pos hx
  rw [peak,Real.log_exp] at hl
  exact (top_line (peak_pos.trans_le hx) ((peak_pos.le.trans hx).trans hxy)).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hxy) (by linarith only [hl])))

lemma arc (hu : 0 ≤ u) (huz : u ≤ z) (hzv : z ≤ v) :
    negMulLog z ≤ negMulLog u + rise v - rise u := by
  unfold rise
  rcases le_total u peak with h|h
  · rw [min_eq_left h,add_comm,add_sub_cancel_right]
    rcases le_total z peak with hz|hz
    · exact rising (hu.trans huz) (le_min hzv hz) (min_le_right _ _)
    · rw [min_eq_right (hz.trans hzv)]
      exact falling le_rfl hz
  · rw [min_eq_right h,min_eq_right ((h.trans huz).trans hzv),add_sub_cancel_right]
    exact falling h huz

lemma prim_deriv (hx : 0 < x) : HasDerivAt primitive (negMulLog x) x := by
  have hh := (((hasDerivAt_id' x).pow 2).div_const 4).add
    (((hasDerivAt_id' x).mul (hasDerivAt_negMulLog hx.ne')).div_const 2)
  convert hh using 1
  · rfl
  · unfold negMulLog
    norm_num
    ring

lemma cell (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hs : x*(v-u) ≤ 1) :
    x*(primitive v-primitive u) ≤ negMulLog u + rise v - rise u := by
  rcases huv.eq_or_lt with h|h
  · rw [h,sub_self,mul_zero,add_sub_cancel_right]
    exact negMulLog_nonneg (hu.trans huv) hv
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope primitive negMulLog h
    (show Continuous primitive by unfold primitive; fun_prop).continuousOn
    (fun z hz => prim_deriv (hu.trans_lt hz.1))
  have hk := negMulLog_nonneg (hu.trans hz.1.le) (hz.2.le.trans hv)
  rw [← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he]
  exact (by linarith only [mul_le_mul_of_nonneg_right hs hk] :
    x*(negMulLog z*(v-u)) ≤ negMulLog z).trans (arc hu hz.1.le hz.2.le)

lemma telescope (hx : 0 < x) (m : ℕ) (hm : (m:ℝ) ≤ x) :
    x*(primitive 1-primitive (1-m/x)) ≤
      (∑ i ∈ range m, negMulLog (1-((i:ℝ)+1)/x)) + rise 1 - rise (1-m/x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    have hu : 0 ≤ 1-((m:ℝ)+1)/x := sub_nonneg.mpr ((div_le_one hx).mpr hm)
    have hv : 1-m/x ≤ (1:ℝ) := sub_le_self _ (by positivity)
    have hd : 1-((m:ℝ)+1)/x ≤ 1-m/x := by gcongr; linarith
    have he : x*((1-m/x)-(1-((m:ℝ)+1)/x)) = 1 := by field_simp; ring
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [cell hu hd hv he.le,ih (by linarith)]

theorem rectangles (hx : 0 < x) (m : ℕ) (hm : (m:ℝ) ≤ x) (hm' : x ≤ m+1) :
    x/4-3/8 ≤ ∑ i ∈ range m, negMulLog (1-((i:ℝ)+1)/x) := by
  have hv : 0 ≤ 1-m/x := sub_nonneg.mpr ((div_le_one hx).mpr hm)
  have he : x*(1-m/x-0) ≤ 1 := by
    rw [sub_zero,mul_sub,mul_one,mul_div_cancel₀ _ hx.ne']
    linarith
  have hh := cell le_rfl hv (sub_le_self _ (by positivity)) he
  have h₀ : rise 0 = 0 := by simp [rise,peak_pos.le]
  have h₁ : rise 1 = peak := by
    rw [rise,min_eq_right (by linarith only [peak_lt] : peak ≤ 1)]
    unfold negMulLog peak
    rw [Real.log_exp]
    ring
  have h₂ : primitive 0 = 0 := by simp [primitive]
  have h₃ : primitive 1 = 1/4 := by simp [primitive]
  rw [h₂,h₀,negMulLog_zero] at hh
  have ht := telescope hx m hm
  rw [h₁,h₃] at ht
  linarith only [ht,hh,peak_lt]

end FlatContainers.Phase.Wide

