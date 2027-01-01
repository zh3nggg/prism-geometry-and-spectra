import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The spectra are indexed from zero. The parameter c is 4 divided by the
dimension. No differential operator or domain is assumed.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

def prefixSum (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, a i

def jump (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | k+1 => a (k+1) - a k

def yang (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (a n - a i) * (a n - (1+c)*a i)

structure Admissible (c : ℝ) (a : ℕ → ℝ) : Prop where
  start : a 0 = 1
  mono : Monotone a
  unbounded : Tendsto a atTop atTop
  inequalities : ∀ n, yang c a n ≤ 0

def residual (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  (2+c)*prefixSum a n - n*(a n + a (n-1))

def deviation (c : ℝ) (r a : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, jump r (i+1) * residual c a (i+1)

lemma Admissible.pos (h : Admissible c a) (n : ℕ) : 0 < a n :=
  lt_of_lt_of_le (by rw [h.start]; norm_num) (h.mono (Nat.zero_le n))

@[simp] lemma prefixSum_succ (a : ℕ → ℝ) (n : ℕ) :
    prefixSum a (n+1) = prefixSum a n + a n :=
  sum_range_succ _ _

lemma prefix_pos (h : ∀ i, 0 < a i) (hn : 0 < n) :
    0 < prefixSum a n :=
  sum_pos (fun i _ => h i) (nonempty_range_iff.mpr hn.ne')

@[simp] lemma residual_zero (c : ℝ) (a : ℕ → ℝ) : residual c a 0 = 0 := by
  simp [residual,prefixSum]

lemma difference (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    residual c a (n+1) - residual c a n =
      c*a n - (n+1)*jump a (n+1) - n*jump a n := by
  cases n with
  | zero => simp [residual,prefixSum,jump]; ring
  | succ n =>
    unfold residual
    rw [prefixSum_succ]
    simp only [jump,Nat.add_sub_cancel,Nat.cast_succ]
    ring

lemma second_difference (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    residual c a (n+2) - residual c a (n+1) -
      (residual c a (n+1) - residual c a n) =
    c*jump a (n+1) - (n+2)*jump a (n+2) + n*jump a n := by
  rw [difference,difference]
  rw [show jump a (n+1) = a (n+1) - a n from rfl]
  push_cast
  ring

lemma yang_expansion (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    yang c a n = n*(a n)^2 - (2+c)*a n*prefixSum a n +
      (1+c)*∑ i ∈ range n, (a i)^2 := by
  unfold yang prefixSum
  have hc : (n:ℝ)*(a n)^2 = ∑ _ ∈ range n, (a n)^2 := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [hc]
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

@[simp] lemma yang_zero (c : ℝ) (a : ℕ → ℝ) : yang c a 0 = 0 := by
  simp [yang]

theorem yang_succ (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    yang c a (n+1) = yang c a n - jump a (n+1)*residual c a (n+1) := by
  rw [yang_expansion,yang_expansion, sum_range_succ, jump, residual,
    prefixSum_succ,Nat.add_sub_cancel]
  push_cast
  ring

lemma linear (c : ℝ) (a r : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    residual c (fun i => a i-x*r i) n = residual c a n - x*residual c r n := by
  simp only [residual,prefixSum,sum_sub_distrib,← mul_sum]
  ring

@[simp] lemma deviation_zero (c : ℝ) (r a : ℕ → ℝ) : deviation c r a 0 = 0 := by
  simp [deviation]

lemma deviation_succ (c : ℝ) (r a : ℕ → ℝ) (n : ℕ) :
    deviation c r a (n+1) = deviation c r a n + jump r (n+1) * residual c a (n+1) :=
  sum_range_succ _ _

lemma center_form (hr : ∀ i, residual c r i = 0) (a : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    yang c (fun i => a i - x*r i) n = yang c a n + x*deviation c r a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [yang_succ, ih, yang_succ, linear, hr, deviation_succ]
    simp only [jump]
    ring

/-- An exact decomposition of the supporting linear inequality.
Every summand on the right is nonnegative on an admissible sequence. -/
theorem defect_identity (hr : ∀ i, residual c r i = 0)
    (hx : x*prefixSum r n = prefixSum a n) :
    x*deviation c r a n =
      -yang c a n + n*(a n-x*r n)^2 + (1+c)*∑ i ∈ range n, (a i-x*r i)^2 := by
  have hh : prefixSum (fun i => a i - x*r i) n = 0 := by
    simpa only [prefixSum,sum_sub_distrib,← mul_sum,sub_eq_zero] using hx.symm
  have he := center_form hr a x n
  rw [yang_expansion,hh] at he
  linarith only [he]

theorem tangent (hc : 0 < c) (hr : ∀ i, residual c r i = 0)
    (hp : ∀ i, 0 < r i) (h0 : r 0 = 1) (ha : Admissible c a) (hn : 0 < n) :
    0 ≤ deviation c r a n ∧
    (deviation c r a n = 0 → ∀ i ≤ n, a i = r i) := by
  let x := prefixSum a n / prefixSum r n
  have hx : 0 < x := div_pos (prefix_pos ha.pos hn) (prefix_pos hp hn)
  have he := defect_identity hr (show x*prefixSum r n = prefixSum a n from
    div_mul_cancel₀ _ (prefix_pos hp hn).ne')
  have hp₁ : 0 ≤ -yang c a n := neg_nonneg.mpr (ha.inequalities n)
  have hp₂ : 0 ≤ (n:ℝ)*(a n-x*r n)^2 := by positivity
  have hv : 0 ≤ ∑ i ∈ range n, (a i-x*r i)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hp₃ : 0 ≤ (1+c)*∑ i ∈ range n, (a i-x*r i)^2 := by positivity
  constructor
  · apply nonneg_of_mul_nonneg_right _ hx
    rw [he]
    exact add_nonneg (add_nonneg hp₁ hp₂) hp₃
  intro hz
  rw [hz,mul_zero] at he
  have h₂ : (n:ℝ)*(a n-x*r n)^2 = 0 :=
    le_antisymm (by linarith only [hp₁,hp₃,he]) hp₂
  have h₃ : (1+c)*∑ i ∈ range n, (a i-x*r i)^2 = 0 :=
    le_antisymm (by linarith only [hp₁,hp₂,he]) hp₃
  have hs := (mul_eq_zero.mp h₃).resolve_left (by positivity)
  have heq : ∀ i ≤ n, a i = x*r i := by
    intro i hi
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rcases hi.eq_or_lt with rfl|hlt
    · exact (mul_eq_zero.mp h₂).resolve_left (by positivity)
    · exact (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs i
        (mem_range.mpr hlt)
  have h1 := heq 0 (Nat.zero_le _)
  rw [h0,mul_one,ha.start] at h1
  simpa only [← h1,one_mul] using heq

end FlatContainers.Yang
end
