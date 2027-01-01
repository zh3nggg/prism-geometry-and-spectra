import Gpt.YangDimensionRaw
import Gpt.YangDimensionCut

/-!
Sorting one adjacent inversion preserves all Yang inequalities.
A unique optimizer must therefore come in nondecreasing order.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

open Window

def exchange (a : ℕ → ℝ) (n i : ℕ) :=
  if i = n then a (n+1) else if i = n+1 then a n else a i

lemma left_value (a : ℕ → ℝ) (n : ℕ) : exchange a n n = a (n+1) := by
  simp [exchange]

lemma right_value (a : ℕ → ℝ) (n : ℕ) : exchange a n (n+1) = a n := by
  simp [exchange]

lemma exchange_before (a : ℕ → ℝ) (h : m < n) : exchange a n m = a m := by
  simp [exchange,h.ne,(Nat.lt_succ_of_lt h).ne]

lemma exchange_after (a : ℕ → ℝ) (h : n+2 ≤ m) : exchange a n m = a m := by
  simp [exchange,show m ≠ n by omega,show m ≠ n+1 by omega]

lemma exchange_cost (c : ℝ) (a : ℕ → ℝ) (h : n+2 ≤ m) (t : ℝ) :
    Window.cost c (exchange a n) m t = Window.cost c a m t := by
  induction m,h using Nat.le_induction with
  | base =>
    have hh := cost_congr (fun _ hi => exchange_before (n := n) a hi) c t
    rw [cost_add,cost_add,hh,right_value,left_value,cost_add c a (n+1),cost_add c a n]
    ring
  | succ k hk ih =>
    rw [cost_add,ih,exchange_after a hk,cost_add c a k]

lemma crossing (hc : 0 < c) (ha : Raw c a) (hu : a (n+1) < a n) :
    a n < (1+c)*a (n+1) := by
  have hh := (ha.bounds hc (n+1)).1
  rw [prefixSum_succ] at hh
  push_cast at hh
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) n)
  have he : prefixSum a n < n*a (n+1) := by linarith only [hu,hh]
  exact ((ha.bounds hc n).2.trans_lt (mul_lt_mul_of_pos_left he
    (by positivity))).trans_eq (mul_left_comm _ _ _)

lemma swapped_costs (hc : 0 < c) (ha : Raw c a) (hu : a (n+1) < a n) :
    yang c (exchange a n) n ≤ 0 ∧ yang c (exchange a n) (n+1) ≤ 0 := by
  have he := crossing hc ha hu
  have hz : a (n+1) < (1+c)*a n := by linarith only [hu,mul_pos hc (ha.pos hc n)]
  constructor
  · have hh := ha.inequalities (n+1)
    rw [← cost_eq,cost_add] at hh
    rw [← cost_eq,left_value,cost_congr (fun _ hi => exchange_before a hi)]
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu.le) (sub_nonpos.mpr hz.le))) hh
  rw [← cost_eq,right_value,cost_add,left_value,cost_congr (fun _ hi => exchange_before a hi)]
  exact add_nonpos (ha.inequalities n)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le) (sub_nonpos.mpr he.le))

theorem Raw.exchange (hc : 0 < c) (ha : Raw c a) (hu : a (n+1) < a n) :
    Raw c (Energy.exchange a n) := by
  have hn : 0 < n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    exact hu.not_ge (ha.start.le.trans (ha.floor hc 1))
  refine ⟨(exchange_before a hn).trans ha.start,?_⟩
  intro i
  rcases lt_or_ge i n with hi | hi
  · rw [← cost_eq,exchange_before a hi,
      cost_congr (fun _ hj => exchange_before a (hj.trans hi))]
    exact ha.inequalities _
  have hp := swapped_costs hc ha hu
  rcases hi.eq_or_lt with rfl | hi
  · exact hp.1
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · exact hp.2
  rw [← cost_eq,exchange_after a hi,exchange_cost c a hi]
  exact ha.inequalities _

lemma law_exchange {K : ℝ} (ha : law c a K) (n : ℕ) :
    law c (exchange a n) K := by
  unfold law normalized at ha ⊢
  apply ha.congr'
  filter_upwards [eventually_ge_atTop (n+2)] with i hi
  rw [exchange_after a hi]

end Energy

end FlatContainers.Yang
end
