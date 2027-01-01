import Gpt.YangDimensionForm
import Mathlib.Analysis.PSeries

/-!
The strictly increasing sequence saturating every endpoint inequality.
The sign change at c = 1 is visible in the consecutive weighted gaps.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

def gap (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => c
  | n+2 => (c*gap c (n+1)+n*gap c n)/(n+2)

def ladder (c : ℝ) (n : ℕ) := ∑ i ∈ range (n+1), gap c i

lemma gap_rec (c : ℝ) (n : ℕ) :
    (n+2)*gap c (n+2) = c*gap c (n+1)+n*gap c n := by
  rw [gap,mul_div_cancel₀ _ (by positivity)]

lemma gap_pos (hc : 0 < c) (n : ℕ) : 0 < gap c n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gap]
  | one => simpa [gap] using hc
  | more n h₀ h₁ => rw [gap]; positivity

@[simp] lemma ladder_zero (c : ℝ) : ladder c 0 = 1 := by
  simp [ladder,gap]

lemma ladder_step (c : ℝ) (n : ℕ) : jump (ladder c) n = gap c n := by
  cases n with
  | zero => simp [jump,gap]
  | succ n => rw [jump,ladder,sum_range_succ,← ladder,add_sub_cancel_left]

lemma ladder_strict (hc : 0 < c) : StrictMono (ladder c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact sub_pos.mp (show 0 < jump (ladder c) (n+1) by
    rw [ladder_step]; exact gap_pos hc _)

lemma ladder_pos (hc : 0 < c) (n : ℕ) : 0 < ladder c n :=
  lt_of_lt_of_le (by rw [ladder_zero]; norm_num)
    ((ladder_strict hc).monotone (Nat.zero_le n))

@[simp] theorem ladder_residual (c : ℝ) (n : ℕ) : residual c (ladder c) n = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := difference c (ladder c) 0
    simpa [ladder_step,gap] using h
  | more n h₀ h₁ =>
    have h := second_difference c (ladder c) n
    simp only [h₀,h₁,ladder_step] at h
    linarith only [h,gap_rec c n]

@[simp] theorem ladder_exact (c : ℝ) (n : ℕ) : yang c (ladder c) n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [yang_succ,ih,ladder_residual,mul_zero,sub_zero]

lemma harmonic_growth (hx : 0 < x)
    (h : ∀ i : ℕ, x/(i+1) ≤ a (i+1) - a i) :
    Tendsto a atTop atTop := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hx
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (b-a 0))] with n hn
  change b-a 0 ≤ x*(∑ i ∈ range n, (1/(i+1) : ℝ)) at hn
  rw [mul_sum] at hn
  have hh : ∀ i ∈ range n, x*(1/(i+1) : ℝ) ≤ a (i+1) - a i :=
    fun i _ => by simpa only [← mul_div_assoc,mul_one] using h i
  have ha := hn.trans (sum_le_sum hh)
  rw [sum_range_sub] at ha
  exact (sub_le_sub_iff_right _).mp ha

lemma gap_lower (hc : 0 < c) (n : ℕ) :
    min c (c*c) ≤ (n+1)*gap c (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gap]
  | one =>
    apply (min_le_right c (c*c)).trans
    norm_num [gap]
    linarith
  | more n h₀ _ =>
    have h := gap_rec c (n+1)
    have hp := mul_pos hc (gap_pos hc (n+1+1))
    push_cast at h ⊢
    linarith only [h,hp,h₀]

theorem ladder_admissible (hc : 0 < c) : Admissible c (ladder c) := by
  refine ⟨ladder_zero c,(ladder_strict hc).monotone,?_,fun n => (ladder_exact _ _).le⟩
  apply harmonic_growth (lt_min hc (mul_pos hc hc))
  intro i
  change _ ≤ jump (ladder c) (i+1)
  rw [ladder_step,div_le_iff₀ (by positivity),mul_comm (gap c _)]
  exact gap_lower hc i

/-- First difference of the weighted gaps. -/
def tilt (c : ℝ) (n : ℕ) := (n+1)*gap c (n+1)-n*gap c n

lemma tilt_pair (c : ℝ) (n : ℕ) : tilt c (n+1)+tilt c n = c*gap c (n+1) := by
  unfold tilt
  push_cast
  linarith only [gap_rec c n]

lemma tilt_rec (c : ℝ) (n : ℕ) : (n+2)*tilt c (n+2) =
    (c-1)*tilt c (n+1)+(n+1)*tilt c n := by
  have h := tilt_pair c (n+1)
  have he : tilt c (n+1) = (n+2)*gap c (n+2)-(n+1)*gap c (n+1) := by
    unfold tilt
    push_cast
    ring
  linarith only [congrArg (fun y : ℝ => (n+2)*y) h,
    congrArg (fun y : ℝ => (n+1)*y) (tilt_pair c n),
    congrArg (fun y : ℝ => c*y) he]

@[simp] lemma tilt_zero (c : ℝ) : tilt c 0 = c := by simp [tilt,gap]

@[simp] lemma tilt_one (c : ℝ) : tilt c 1 = c*(c-1) := by
  have h := tilt_pair c 0
  rw [tilt_zero, show gap c (0+1) = c by simp [gap]] at h
  linarith only [h]

theorem tilt_nonneg (hc : 1 ≤ c) (n : ℕ) : 0 ≤ tilt c n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [tilt_zero]; linarith
  | one => rw [tilt_one]; exact mul_nonneg (by linarith) (sub_nonneg.mpr hc)
  | more n h₀ h₁ =>
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < n+2 by positivity)
    rw [tilt_rec]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc) h₁) (by positivity)

end FlatContainers.Yang
end
