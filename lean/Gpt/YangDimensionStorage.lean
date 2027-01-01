import Gpt.YangDimensionFold

/-!
Repeated eigenvalues are allowed. The residuals of the saturated
inequalities need not be nonnegative, but their partial sums are.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Fold

def state (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  residual c a n - n*jump a n

def reserve (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  stock (state c a n) (c*a n) n

def mass (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, residual c a (i+1)

lemma dichotomy (h : ∀ i, yang c a i = 0) (n : ℕ) :
    (a (n+1) = a n ∧ residual c a (n+1) = state c a n + c*a n ∧
      state c a (n+1) = state c a n + c*a n) ∨
    (residual c a (n+1) = 0 ∧ state c a (n+1) = -(state c a n + c*a n)) := by
  have hd := difference c a n
  have he := yang_succ c a n
  rw [h,h,zero_sub,eq_comm,neg_eq_zero] at he
  rcases mul_eq_zero.mp he with hj | hr
  · have hh := sub_eq_zero.mp (show a (n+1) - a n = 0 from hj)
    left
    refine ⟨hh,?_,?_⟩ <;> unfold state <;> rw [hj] at hd <;>
      (try simp only [hj,mul_zero,sub_zero]) <;> linarith only [hd]
  · right
    refine ⟨hr,?_⟩
    unfold state
    push_cast
    linarith only [hd,hr]

lemma state_bound (hc : 0 < c) (ha : Admissible c a) (h : ∀ i, yang c a i = 0)
    (n : ℕ) : |state c a n| ≤ n*(c*a n) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    have hu := carry ih (mul_pos hc (ha.pos n)).le
    have hh := hu.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ha.mono (Nat.le_succ n)) hc.le) (Nat.cast_nonneg _))
    rcases dichotomy h n with ⟨_,_,hi⟩ | ⟨_,hi⟩
    · rwa [hi]
    · rwa [hi,abs_neg]

lemma reserve_step (hc : 0 < c) (ha : Admissible c a) (h : ∀ i, yang c a i = 0)
    (n : ℕ) : reserve c a (n+1) ≤ reserve c a n + residual c a (n+1) := by
  have hh := state_bound hc ha h n
  have hu := (mul_pos hc (ha.pos n)).le
  unfold reserve
  refine le_trans (stock_anti (mul_le_mul_of_nonneg_left
    (ha.mono (Nat.le_succ n)) hc.le) _ _) ?_
  rcases dichotomy h n with ⟨_,hr,hi⟩ | ⟨hr,hi⟩
  · rw [hi,hr,increment hu hh]
  · rw [hi,hr,add_zero,reflect,saturated hu hh]

lemma mass_step (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    mass c a (n+1) = mass c a n + residual c a (n+1) :=
  sum_range_succ _ _

theorem mass_nonneg (hc : 0 < c) (ha : Admissible c a) (h : ∀ i, yang c a i = 0)
    (n : ℕ) : 0 ≤ mass c a n := by
  refine le_trans (stock_nonneg (state c a n) (c*a n) n) ?_
  change reserve c a n ≤ mass c a n
  induction n with
  | zero => simp [reserve,stock,mass]
  | succ n ih =>
    rw [mass_step]
    exact (reserve_step hc ha h n).trans (add_le_add_left ih _)

end Fold

end FlatContainers.Yang
end
