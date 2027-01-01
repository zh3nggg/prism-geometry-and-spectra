import Gpt.YangDimensionDrive
import Gpt.YangDimensionLower
import Gpt.YangDimensionCalculus

/-!
After an arbitrary prefix, place a single entry at or above the
centre, then use zero linear residuals. Sorting the tail is unnecessary.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {N : ℕ} {u K s : ℝ}

def splice (c : ℝ) (a : ℕ → ℝ) (N : ℕ) :=
  solve c (fun i => if i ≤ N then residual c a i else 0)

lemma splice_residual (c : ℝ) (a : ℕ → ℝ) (N i : ℕ) :
    residual c (splice c a N) i = if i ≤ N then residual c a i else 0 := by
  apply solves
  simp

lemma splice_same (ha : Relaxed c a) (hn : n ≤ N) : splice c a N n = a n := by
  refine (agree_until (c := c) (by rw [splice,solve_zero,ha.start]) ?_).1
  intro i hi
  rw [splice_residual,show (if i ≤ N then residual c a i else 0) = residual c a i by simp [hi.trans hn]]

lemma splice_sum (ha : Relaxed c a) (hn : n ≤ N+1) :
    prefixSum (splice c a N) n = prefixSum a n :=
  sum_congr rfl fun _ hi => splice_same ha (by have := mem_range.mp hi; omega)

lemma splice_good (ha : Relaxed c a) (N : ℕ) : Raw c (splice c a N) := by
  refine ⟨rfl,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ i ih =>
    rcases le_or_gt (i+1) N with h|h
    · rw [← Window.cost_eq,splice_same ha h,Window.cost_congr
        (fun _ hi => splice_same ha (hi.le.trans h)),Window.cost_eq]
      exact ha.inequalities _
    rw [yang_succ,splice_residual,show (if i+1 ≤ N then residual c a (i+1) else 0) = 0 by simp [not_le.mpr h],mul_zero,sub_zero]
    exact ih

lemma splice_step (h : N ≤ n) (c : ℝ) (a : ℕ → ℝ) :
    ((n:ℝ)+1)*prefixSum (splice c a N) (n+2) =
      (2+c)*prefixSum (splice c a N) (n+1) + ((n:ℝ)+1)*prefixSum (splice c a N) n := by
  have he := splice_residual c a N (n+1)
  simp only [not_le.mpr (Nat.lt_succ_of_le h),↓reduceIte,residual,Nat.cast_succ,
    Nat.add_sub_cancel] at he
  rw [prefixSum_succ (splice c a N) (n+1)]
  linarith only [he,congrArg (fun x : ℝ => ((n:ℝ)+1)*x)
    (prefixSum_succ (splice c a N) n)]

def power (c : ℝ) (n : ℕ) := (n:ℝ)^(1+c/2)

lemma power_step (hc : 0 < c) (hu : c ≤ 1) (hn : 0 < n) :
    ((n:ℝ)+1)*power c (n+2) ≤ (2+c)*power c (n+1) + ((n:ℝ)+1)*power c n := by
  have hp : (0:ℝ) < n := by positivity
  have hv : (0:ℝ) < n+1 := by positivity
  have hd : (1:ℝ)/((n:ℝ)+1) < 1 := by rw [div_lt_iff₀ hv]; linarith
  have he := symmetric_power (by positivity) hd (half_pos hc) (by linarith)
  have he' := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hv.le (1+c/2))
  rw [add_mul,← Real.mul_rpow (by positivity) hv.le,
    ← Real.mul_rpow (sub_nonneg.mpr hd.le) hv.le,add_mul,sub_mul,one_mul,
    div_mul_cancel₀ _ hv.ne',show (n:ℝ)+1+1 = n+2 by ring,add_sub_cancel_right] at he'
  simp only [power,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
  apply le_trans (mul_le_mul_of_nonneg_left he' hv.le)
  field_simp
  exact le_of_eq (by ring)

lemma propagate (hc : 0 < c) (hu : c ≤ 1) (hn : 0 < N) (hx : 0 ≤ x)
    (h₀ : x*power c N ≤ prefixSum (splice c a N) N)
    (h₁ : x*power c (N+1) ≤ prefixSum (splice c a N) (N+1))
    (h : N ≤ n) : x*power c n ≤ prefixSum (splice c a N) n := by
  suffices hh : x*power c n ≤ prefixSum (splice c a N) n ∧
      x*power c (n+1) ≤ prefixSum (splice c a N) (n+1) from hh.1
  induction n,h using Nat.le_induction with
  | base => exact ⟨h₀,h₁⟩
  | succ k hk ih =>
    refine ⟨ih.2,?_⟩
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
    rw [splice_step hk]
    linarith only [mul_le_mul_of_nonneg_left (power_step hc hu (hn.trans_le hk)) hx,
      mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ 2+c by positivity),
      mul_le_mul_of_nonneg_left ih.1 (show (0:ℝ) ≤ k+1 by positivity)]

end Certificate

end FlatContainers.Yang
end
