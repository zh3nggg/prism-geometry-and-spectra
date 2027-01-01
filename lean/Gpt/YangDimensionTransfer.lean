import Gpt.YangDimensionClass

/-! A finite redistribution that keeps the sum of the changed entries fixed.
All but finitely many Yang polynomials change by the same constant. -/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

variable {N : ℕ} {t : ℝ}

def transfer (a : ℕ → ℝ) (N m : ℕ) (t : ℝ) (i : ℕ) :=
  if i < N then (1-t)*a i
  else if i=m then a i+t*prefixSum a N else a i

lemma transfer_continuous (a : ℕ → ℝ) (N m : ℕ) :
    Continuous (transfer a N m) := by
  apply continuous_pi
  intro i
  by_cases hi : i < N
  · simp only [transfer,hi,↓reduceIte]
    fun_prop
  by_cases he : i=m
  · subst i
    simp only [transfer,hi,↓reduceIte]
    fun_prop
  simp only [transfer,hi,he,↓reduceIte]
  exact continuous_const

@[simp] lemma transfer_zero (a : ℕ → ℝ) (N m : ℕ) : transfer a N m 0 = a := by
  funext i
  simp [transfer]

lemma transfer_prefix (a : ℕ → ℝ) (t : ℝ) (hm : N ≤ m) :
    prefixSum (transfer a N m t) (m+1) = prefixSum a (m+1) := by
  have he (k : ℕ) (hk : N ≤ k) (hk' : k ≤ m) :
      prefixSum (transfer a N m t) k = prefixSum a k - t*prefixSum a N := by
    induction k, hk using Nat.le_induction with
    | base =>
      have hh : prefixSum (transfer a N m t) N = (1-t)*prefixSum a N := by
        unfold prefixSum
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by simp [transfer,mem_range.mp hi]
      rw [hh]
      ring
    | succ k hk ih =>
      rw [prefixSum_succ,prefixSum_succ a, ih (by omega)]
      rw [show transfer a N m t k = a k by
        simp [transfer,not_lt.mpr hk,show k ≠ m by omega]]
      ring
  rw [prefixSum_succ,prefixSum_succ a,he _ hm le_rfl]
  rw [show transfer a N m t m = a m + t*prefixSum a N by simp [transfer,not_lt.mpr hm]]
  ring

lemma transfer_rest (a : ℕ → ℝ) (t : ℝ) (hm : N ≤ m) (hi : m+1 ≤ n) :
    transfer a N m t n = a n := by
  simp [transfer,show ¬n<N by omega,show n ≠ m by omega]

lemma transfer_delta (c : ℝ) (a : ℕ → ℝ) (t : ℝ) (hm : N ≤ m) (hi : m+1 ≤ n) :
    yang c (transfer a N m t) n - yang c a n =
      yang c (transfer a N m t) (m+1) - yang c a (m+1) := by
  have hh (k : ℕ) (hk : m+1 ≤ k) :
      prefixSum (transfer a N m t) k = prefixSum a k := by
    induction k, hk using Nat.le_induction with
    | base => exact transfer_prefix a t hm
    | succ j hj ih => rw [prefixSum_succ,ih,transfer_rest _ _ hm hj,prefixSum_succ]
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [yang_succ,yang_succ c a,jump,jump,residual,residual,Nat.add_sub_cancel,
      hh (i+1) (by omega),transfer_rest _ _ hm hi, transfer_rest _ _ hm (Nat.le_succ_of_le hi)]
    linarith only [ih]

lemma transfer_first (c : ℝ) (a : ℕ → ℝ) (t : ℝ) (hn : n < N) (m : ℕ) :
    yang c (transfer a N m t) n = (1-t)^2*yang c a n := by
  unfold yang
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := lt_trans (mem_range.mp hi) hn
  simp only [transfer,hn,hi',↓reduceIte]
  ring

lemma rescale (c : ℝ) (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    yang c (fun i => t*a i) n = t^2*yang c a n := by
  unfold yang
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

end Energy

end FlatContainers.Yang
end
