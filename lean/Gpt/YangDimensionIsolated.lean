import Gpt.YangDimensionWeyl

/-!
Strict steps of an optimum cannot occur on two consecutive
distinct levels. Indeed a small redistribution between them
would preserve the leading coefficient and all other tests.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

open Window

variable {K t : ℝ}

def average (a : ℕ → ℝ) (n : ℕ) (t : ℝ) (i : ℕ) :=
  if i = n then a i+t else if i = n+1 then a i-t else a i

lemma average_zero (a : ℕ → ℝ) (n : ℕ) : average a n 0 = a := by
  ext i
  simp [average]

lemma average_head (a : ℕ → ℝ) (t : ℝ) (h : m < n) :
    average a n t m = a m := by
  simp [average,h.ne,(Nat.lt_succ_of_lt h).ne]

lemma average_left (a : ℕ → ℝ) (n : ℕ) (t : ℝ) : average a n t n = a n+t := by
  simp [average]

lemma average_right (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    average a n t (n+1) = a (n+1)-t := by
  simp [average]

lemma average_after (a : ℕ → ℝ) (t : ℝ) (h : n+2 ≤ m) :
    average a n t m = a m := by
  simp [average,show m ≠ n by omega,show m ≠ n+1 by omega]

lemma average_cost (c : ℝ) (a : ℕ → ℝ) (h : n+2 ≤ m) (t z : ℝ) :
    Window.cost c (average a n t) m z =
      Window.cost c a m z - 2*(1+c)*t*(a (n+1)-a n-t) := by
  induction m,h using Nat.le_induction with
  | base =>
    have hh := cost_congr (fun _ hi => average_head (n := n) a t hi) c z
    rw [cost_add,cost_add,hh,average_left,average_right,cost_add c a (n+1),cost_add c a n]
    ring
  | succ k hk ih =>
    rw [cost_add,ih,average_after a t hk,cost_add c a k]
    ring

lemma average_cont (c : ℝ) (a : ℕ → ℝ) (n i : ℕ) :
    Continuous (fun t => yang c (average a n t) i) := by
  refine (continuous_yang c i).comp (continuous_pi fun j => ?_)
  unfold average
  split_ifs <;> fun_prop

lemma average_good (hc : 0 < c) (ha : Raw c a) (hn : 0 < n)
    (hy : yang c a n < 0) (hy' : yang c a (n+1) < 0)
    (hg : a n < a (n+1)) :
    ∃ t : ℝ, 0 < t ∧ Raw c (average a n t) := by
  have hh (i : ℕ) (h : yang c a i < 0) :
      ∀ᶠ t : ℝ in 𝓝 0, yang c (average a n t) i < 0 := by
    refine ((average_cont c a n i).tendsto 0).eventually (eventually_lt_nhds (b := 0) ?_)
    rwa [average_zero]
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he,hf,hk⟩ :=
    (hu.and (((hh n hy).and ((hh _ hy').and (eventually_lt_nhds (sub_pos.mpr hg)))).filter_mono
      nhdsWithin_le_nhds)).exists
  refine ⟨t,ht,(average_head a t hn).trans ha.start,?_⟩
  intro i
  rcases lt_or_ge i n with hi | hi
  · rw [← cost_eq,average_head a t hi,
      cost_congr (fun _ hj => average_head a t (hj.trans hi))]
    exact ha.inequalities _
  rcases hi.eq_or_lt with rfl | hi
  · exact he.le
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · exact hf.le
  rw [← cost_eq,average_after a t hi,average_cost c a hi,cost_eq]
  exact (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))).trans
    (ha.inequalities _)

theorem Optimal.isolated (hc : 0 < c) (ha : Optimal c a K) (h : a n < a (n+1)) :
    yang c a n = 0 ∨ yang c a (n+1) = 0 := by
  by_contra! hh
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h₀
    · exact (hh.1 (by simp)).elim
    exact h₀
  obtain ⟨t,ht,hb⟩ := average_good hc ha.good hn
    (lt_of_le_of_ne (ha.good.inequalities _) hh.1)
    (lt_of_le_of_ne (ha.good.inequalities _) hh.2) h
  have hl : law c (average a n t) K := by
    apply ha.limit.congr'
    filter_upwards [eventually_ge_atTop (n+2)] with i hi
    rw [normalized,normalized,average_after a t hi]
  have he := congrFun (ha.unique hc hb hl) n
  rw [average_left] at he
  linarith only [ht,he]

theorem Best.unbounded_equalities (hc : 0 < c) (ha : Best c a K) (N : ℕ) :
    ∃ n ≥ N, yang c a n = 0 := by
  by_contra! h
  have hh (n : ℕ) (hn : N ≤ n) : a n ≤ a N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      refine le_trans (le_of_not_gt fun hg => ?_) ih
      exact (ha.extremal.isolated hc hg).elim (h _ hi) (h _ (by omega))
  obtain ⟨i,hi,hu⟩ :=
    ((eventually_ge_atTop N).and (ha.good.unbounded.eventually (eventually_gt_atTop (a N)))).exists
  exact hu.not_ge (hh i hi)

#print axioms Optimal.isolated
#print axioms Best.unbounded_equalities

end Energy

end FlatContainers.Yang
end
