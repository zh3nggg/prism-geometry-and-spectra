import Gpt.YangDimensionKnot
import Gpt.YangDimensionWeyl

/-!
A finite uniform bound on the clipped moments forces divergence
and a positive coefficient. The optimal bound singles out the
unique optimal sequence among all relaxed competitors.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Window

open Energy

variable {K L t d : ℝ}

def under (c d : ℝ) (a : ℕ → ℝ) :=
  ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → mean c a n t ≤ d

lemma double_lower (ha : Relaxed c a) (n : ℕ) :
    n*(a n)^2 ≤ riesz a n (2*a n) := by
  calc
    _ = ∑ _ ∈ range n, (a n)^2 := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ (ha.pos n).le
      refine le_trans ?_ (le_max_left _ _)
      linarith only [ha.mono (mem_range.mp hi).le]

lemma detect (hc : 0 < c) (ha : Relaxed c a) (hu : under c d a) (hn : 0 < n) :
    1 ≤ 4*d*(2*normalized c a n) ^ (2/c) := by
  have hp := ha.pos n
  have ht := ha.mono (Nat.zero_le n)
  rw [ha.start] at ht
  have hw : 1 ≤ 2*a n := by linarith
  have he := (double_lower ha n).trans ((div_le_iff₀ (by positivity)).mp (hu n _ hw))
  rw [exponent,Real.rpow_add (by positivity), Real.rpow_two] at he
  rw [normalized, ← mul_div_assoc,Real.div_rpow (by positivity) (by positivity),
    power_cancel hc hn]
  rw [← mul_div_assoc,one_le_div (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [he]

lemma under.positive (hc : 0 < c) (ha : Relaxed c a) (hu : under c d a)
    (hL : 0 ≤ L) (hl : law c a L) : 0 < L := by
  refine lt_of_le_of_ne hL ?_
  intro he
  subst L
  unfold law at hl
  have hp : 0 < 2/c := by positivity
  have hh := ((hl.const_mul 2).rpow_const (p := 2/c) (Or.inr hp.le)).const_mul (4*d)
  have he := ge_of_tendsto hh (eventually_atTop.2 ⟨1,fun _ hn => detect hc ha hu hn⟩)
  rw [mul_zero,Real.zero_rpow hp.ne',mul_zero] at he
  exact zero_lt_one.not_ge he

lemma price_anti (hc : 0 < c) (hL : 0 < L) (hl : L < K) : price c K < price c L :=
  div_lt_div_of_pos_left (factor_pos hc) (by positivity)
    (Real.rpow_lt_rpow hL.le hl (by positivity))

lemma best_lower (hc : 0 < c) (ha : Best c a K) (hb : Relaxed c b) (hu : under c d b) :
    price c K ≤ d ∧ (price c K = d → b = a) := by
  obtain ⟨L,hL,hl⟩ := universal_law hc hb.feasible
  have hp := hu.positive hc hb hL hl
  have h₀ := ha.greatest _ hb _ hl
  have h₁ := le_of_tendsto (knot_limit hc hb hp hl) (Eventually.of_forall fun i =>
    hu i _ (hb.start.ge.trans (hb.mono (Nat.zero_le i))))
  rcases h₀.eq_or_lt with he | he
  · subst L
    exact ⟨h₁,fun _ => ha.unique hc (admissible_of_law hc hb hp hl) hl⟩
  have hr := (price_anti hc hp he).trans_le h₁
  exact ⟨hr.le,fun h => (hr.ne h).elim⟩

theorem unique_under (hc : 0 < c) (ha : Best c a K) (hb : Relaxed c b) :
    under c (price c K) b ↔ b = a := by
  refine ⟨fun h => (best_lower hc ha hb h).2 rfl,?_⟩
  intro he
  subst b
  exact fun n _ ht => knot_bound hc hb ha.positive ha.limit ht n

end Window

end FlatContainers.Yang
end
