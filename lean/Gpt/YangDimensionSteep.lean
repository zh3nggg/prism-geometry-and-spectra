import Gpt.YangDimensionVariation

/-!
The optimum stays strictly above the centre of every Yang interval.
A return to the same level is impossible. The full discriminant is
controlled by the preceding entry, including after a strict test.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

open Window

variable {K t : ℝ}

lemma slope_pair (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    slopeError c a n + slopeError c a (n+1) = c*a n - 2*residual c a (n+1) := by
  simp only [slopeError,residual,prefixSum_succ,Nat.add_sub_cancel,Nat.cast_succ]
  ring

lemma slope_repeat (c : ℝ) (a : ℕ → ℝ) (h : a (n+1) = a n) :
    slopeError c a (n+1) = slopeError c a n - c*a n := by
  rw [slopeError,slopeError,prefixSum_succ,h]
  push_cast
  ring

lemma slope_initial (c : ℝ) (a : ℕ → ℝ) : slopeError c a 0 = 0 := by
  simp [slopeError,prefixSum]

lemma Best.rise (hc : 0 < c) (ha : Best c a K) (hn : 0 < n)
    (hg : a n < a (n+1)) (h : yang c a n < 0 ∨ slopeError c a n < 0) :
    0 < slopeError c a n ∧ slopeError c a (n+1) < c*a n := by
  obtain ⟨he,hf⟩ := ha.extremal.variation hc hn hg h
  have hr : residual c a (n+1) ≤ 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < jump a (n+1) from sub_pos.mpr hg)
    rw [yang_succ] at he
    linarith only [he,ha.good.inequalities n]
  unfold exchangeSlope at hf
  have hh : slopeError c a (n+1) < c*a n := by
    linarith only [hf,mul_pos (show 0 < 2+c by positivity) (sub_pos.mpr hg)]
  exact ⟨by linarith only [hh,slope_pair c a n,hr],hh⟩

lemma Best.nonneg (hc : 0 < c) (ha : Best c a K) (n : ℕ) :
    0 ≤ slopeError c a n := by
  by_contra! h
  have h₀ : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [slope_initial] at h
    exact hn
  have hh (i : ℕ) (hi : n ≤ i) : slopeError c a i < 0 ∧ a i = a n := by
    induction i,hi using Nat.le_induction with
    | base => exact ⟨h,rfl⟩
    | succ i hi ih =>
      rcases (ha.good.mono (Nat.le_succ i)).eq_or_lt with he|hl
      · rw [slope_repeat c a he.symm]
        exact ⟨sub_neg.mpr (ih.1.trans (mul_pos hc (ha.good.pos i))),he.symm.trans ih.2⟩
      exact ((ha.rise hc (h₀.trans_le hi) hl (.inr ih.1)).1.not_ge ih.1.le).elim
  obtain ⟨i,hi,hu⟩ :=
    ((eventually_ge_atTop n).and (ha.good.unbounded.eventually (eventually_gt_atTop (a n)))).exists
  exact hu.ne (hh i hi).2.symm

lemma next_spread (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    spread c a (n+1) =
      (slopeError c a n - c*a n)^2 - 4*(n+1)*yang c a n := by
  rw [spread,energy,prefixSum_succ,sum_range_succ,slopeError,yang_expansion]
  push_cast
  ring

lemma Best.bound (hc : 0 < c) (ha : Best c a K) (n : ℕ) :
    slopeError c a n < c*a n ∧ a n < a (n+1) := by
  have hh (i : ℕ) (h : slopeError c a i < c*a i) : a i < a (i+1) := by
    refine (ha.good.mono (Nat.le_succ i)).lt_of_ne fun he => ?_
    have ht := ha.nonneg hc (i+1)
    rw [slope_repeat c a he.symm] at ht
    exact h.not_ge (sub_nonneg.mp ht)
  induction n with
  | zero =>
    have h : slopeError c a 0 < c*a 0 := by
      rw [slope_initial]
      exact mul_pos hc (ha.good.pos 0)
    exact ⟨h,hh 0 h⟩
  | succ n ih =>
    have hu : slopeError c a (n+1) ≤ c*a n := by
      rcases (ha.good.inequalities n).eq_or_lt with he|hl
      · have ht := ha.good.inequalities (n+1)
        rw [yang_succ,he] at ht
        have hr : 0 ≤ residual c a (n+1) := by
          apply nonneg_of_mul_nonneg_right _ (show 0 < jump a (n+1) from sub_pos.mpr ih.2)
          linarith only [ht]
        linarith only [hr,ha.nonneg hc n,slope_pair c a n]
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl|hn
        · simp at hl
        exact hn
      exact (ha.rise hc hn ih.2 (.inl hl)).2.le
    have h := hu.trans_lt (mul_lt_mul_of_pos_left ih.2 hc)
    exact ⟨h,hh _ h⟩

theorem Best.structure_bound (hc : 0 < c) (ha : Best c a K) (n : ℕ) :
    a n < a (n+1) ∧ 0 < slopeError c a (n+1) ∧
       spread c a (n+1) ≤ (c*a n)^2 := by
  obtain ⟨h,hg⟩ := ha.bound hc n
  have hp : 0 < slopeError c a (n+1) := by
    rcases (ha.good.inequalities (n+1)).eq_or_lt with he|hl
    · have hq := ha.good.inequalities n
      rw [yang_succ] at he
      have hr : residual c a (n+1) ≤ 0 := by
        apply le_of_mul_le_mul_left _ (show 0 < jump a (n+1) from sub_pos.mpr hg)
        linarith only [he,hq]
      linarith only [hr,h,slope_pair c a n]
    exact (ha.rise hc (Nat.succ_pos n) (ha.bound hc _).2 (.inl hl)).1
  refine ⟨hg,hp,?_⟩
  rcases (ha.good.inequalities n).eq_or_lt with he|hl
  · rw [next_spread,he,mul_zero,sub_zero,← neg_sq,neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h.le) (sub_le_self _ (ha.nonneg hc n)) 2
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp at hl
    exact hn
  have he := (ha.extremal.variation hc hn hg (.inl hl)).1
  rw [identity,he,mul_zero,sub_zero]
  exact pow_le_pow_left₀ hp.le (ha.rise hc hn hg (.inl hl)).2.le 2

theorem Best.strict (hc : 0 < c) (ha : Best c a K) : StrictMono a :=
  strictMono_nat_of_lt_succ fun i => (ha.bound hc i).2

#print axioms Best.structure_bound
#print axioms Best.strict

end Energy

end FlatContainers.Yang
end
