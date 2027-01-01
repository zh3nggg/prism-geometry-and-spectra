import Gpt.YangDimensionCut

/-!
Extending a finite prefix by the center of the next Yang polynomial
or, if larger, the current last value. The normalized prefix sum
then increases. This gives certificates using only finitely many
variables, even when the best infinite sequence is unknown.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy Window

variable {N : ℕ} {u : ℝ}

def center (c : ℝ) (n : ℕ) (u : ℝ) := (2+c)*u/(2*n)

def readout (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  prefixSum a n / (n*((n:ℝ)+1)^(c/2))

lemma minimize (hn : 0 < n) (c : ℝ) (a : ℕ → ℝ) (t : ℝ) :
    Window.cost c a n (center c n (prefixSum a n)) ≤ Window.cost c a n t := by
  have he : Window.cost c a n t - Window.cost c a n (center c n (prefixSum a n))
      = n*(t-center c n (prefixSum a n))^2 := by
    rw [expansion,expansion,center]
    field_simp
    ring
  exact sub_nonneg.mp (he.trans_ge (by positivity))

def build (c : ℝ) (a : ℕ → ℝ) (N : ℕ) : ℕ → ℝ × ℝ
  | 0 => (a 0,a 0)
  | n+1 =>
      let v := build c a N n
      let y := if n+1 < N then a (n+1) else max v.1 (center c (n+1) v.2)
      (y,v.2+y)

def lift (c : ℝ) (a : ℕ → ℝ) (N i : ℕ) := (build c a N i).1

lemma build_sum (c : ℝ) (a : ℕ → ℝ) (N n : ℕ) :
    (build c a N n).2 = prefixSum (lift c a N) (n+1) := by
  induction n with
  | zero => simp [lift,build,prefixSum]
  | succ n ih =>
    rw [prefixSum_succ,← ih]
    rfl

lemma agrees (c : ℝ) (a : ℕ → ℝ) (hi : n < N) : lift c a N n = a n := by
  cases n with
  | zero => rfl
  | succ n => simp [lift,build,hi]

lemma agrees_sum (c : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    prefixSum (lift c a N) N = prefixSum a N :=
  sum_congr rfl fun _ hi => agrees c a (mem_range.mp hi)

lemma chosen (c : ℝ) (a : ℕ → ℝ) (hi : N ≤ n+1) :
    lift c a N (n+1) = max (lift c a N n)
      (center c (n+1) (prefixSum (lift c a N) (n+1))) := by
  rw [← build_sum]
  simp [lift,build,not_lt.mpr hi]

lemma lifted (ha : Relaxed c a) (N : ℕ) : Relaxed c (lift c a N) := by
  refine ⟨ha.start,monotone_nat_of_le_succ ?_,?_⟩
  · intro n
    rcases lt_or_ge (n+1) N with h | h
    · rw [agrees c a h,agrees c a (Nat.lt_of_succ_lt h)]
      exact ha.mono (Nat.le_succ n)
    rw [chosen c a h]
    exact le_max_left _ _
  intro i
  induction i with
  | zero => simp
  | succ n ih =>
    rw [← cost_eq]
    rcases lt_or_ge (n+1) N with h | h
    · rw [agrees c a h,cost_congr (fun _ hi => agrees c a (hi.trans h))]
      exact ha.inequalities _
    rw [chosen c a h]
    rcases le_total (lift c a N n)
        (center c (n+1) (prefixSum (lift c a N) (n+1))) with he | he
    · rw [max_eq_right he]
      exact (minimize (Nat.succ_pos n) _ _ _).trans ((lower c (lift c a N) n).trans_le ih)
    rw [max_eq_left he,lower]
    exact ih

lemma normal_step (hc : 0 < c) (hu : c ≤ 1) (n : ℕ) :
    ((n:ℝ)+1)*((n:ℝ)+2)^(c/2) < ((n:ℝ)+1+c/2)*((n:ℝ)+1)^(c/2) := by
  have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hq := rpow_one_add_lt_one_add_mul_self
    (show (-1:ℝ) ≤ 1/((n:ℝ)+1) by linarith only [one_div_pos.mpr hp])
    ((one_div_pos.mpr hp).ne') (half_pos hc) (show c/2 < 1 by linarith)
  have he : (n:ℝ)+2 = (1+1/((n:ℝ)+1))*((n:ℝ)+1) := by
    field_simp
    ring
  rw [he, Real.mul_rpow (by positivity) hp.le,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hp _)
  convert! mul_lt_mul_of_pos_left hq hp using 1
  field_simp

lemma increases (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hn : 0 < n)
    (hy : center c n (prefixSum a n) ≤ a n) :
    readout c a n < readout c a (n+1) := by
  have hh : ((n:ℝ)+1+c/2)*prefixSum a n ≤ n*(prefixSum a n+a n) := by
    rw [center,div_le_iff₀ (by positivity)] at hy
    linarith only [hy]
  have hw := mul_lt_mul_of_pos_left (normal_step hc hu n) (prefix_pos ha.pos hn)
  have he := mul_le_mul_of_nonneg_right hh
    (Real.rpow_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (c/2))
  rw [readout,readout,prefixSum_succ,div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring]
  linarith only [hw,he]

end Certificate

end FlatContainers.Yang
end
