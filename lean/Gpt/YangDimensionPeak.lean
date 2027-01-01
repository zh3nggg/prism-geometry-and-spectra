import Gpt.YangDimensionCut
import Gpt.YangDimensionMidpoint

/-!
The maximum of one level is attained and its prefix is unique.
Repeated terminal values allow us to optimize over a compact set.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Window

open Energy

variable {z t : ℝ}

structure Peak (c : ℝ) (n : ℕ) (a : ℕ → ℝ) : Prop where
  good : Relaxed c a
  upper : ∀ b : ℕ → ℝ, Relaxed c b → b n ≤ a n

theorem peak_exists (hc : 0 < c) (n : ℕ) : ∃ a, Peak c n a := by
  obtain ⟨a,ha,hh⟩ := (domain_compact hc).exists_isMaxOn
    (show (domain c).Nonempty from ⟨_,relax (ladder_admissible hc)⟩)
    (continuous_apply n).continuousOn
  exact ⟨a,ha,fun b hb => hh hb⟩

def endAt (a : ℕ → ℝ) (n : ℕ) (z : ℝ) (i : ℕ) := if i < n then a i else z

lemma end_eq (a : ℕ → ℝ) (z : ℝ) (hi : n ≤ m) : endAt a n z m = z := by
  simp [endAt,not_lt.mpr hi]

lemma start_eq (a : ℕ → ℝ) (z : ℝ) (hi : m < n) : endAt a n z m = a m := by
  simp [endAt,hi]

lemma end_cost (c : ℝ) (a : ℕ → ℝ) (z : ℝ) (hi : n ≤ m) :
    cost c (endAt a n z) m z = cost c a n z := by
  induction m, hi using Nat.le_induction with
  | base => exact cost_congr (fun _ hi => start_eq a z hi) _ _
  | succ k hk ih =>
    rw [cost_add,ih,end_eq a _ hk,sub_self,zero_mul,add_zero]

lemma end_ok (ha : Relaxed c a) (hn : 0 < n) (hu : ∀ i < n, a i ≤ z)
    (hy : cost c a n z ≤ 0) : Relaxed c (endAt a n z) := by
  refine ⟨(start_eq a z hn).trans ha.start,?_,?_⟩
  · intro i j hij
    rcases lt_or_ge j n with hj | hj
    · rw [start_eq a z (hij.trans_lt hj),start_eq a z hj]
      exact ha.mono hij
    rw [end_eq a z hj]
    rcases lt_or_ge i n with hi | hi
    · exact (start_eq a z hi).trans_le (hu i hi)
    exact (end_eq a z hi).le
  intro i
  rw [← cost_eq]
  rcases lt_or_ge i n with hi | hi
  · rw [start_eq a z hi,cost_congr (fun j hj => start_eq a z (hj.trans hi))]
    exact ha.inequalities _
  rw [end_eq a z hi,end_cost _ _ _ hi]
  exact hy

lemma Peak.cannot_raise (hp : Peak c n a) (hn : 0 < n) (hb : Relaxed c b)
    (hu : ∀ i < n, b i ≤ a n) : 0 ≤ cost c b n (a n) := by
  by_contra! h
  have hh : Continuous (cost c b n) := by unfold cost; fun_prop
  have ht : ∀ᶠ z : ℝ in 𝓝 (a n), cost c b n z < 0 :=
    (hh.tendsto _).eventually (eventually_lt_nhds h)
  have he : ∀ᶠ z : ℝ in 𝓝[>] (a n), a n < z := self_mem_nhdsWithin
  obtain ⟨z,hz,hz'⟩ := (he.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  have hm := hp.upper _ (end_ok hb hn (fun i hi => (hu i hi).trans hz.le) hz'.le)
  rw [end_eq _ _ le_rfl] at hm
  exact hz.not_ge hm

lemma Peak.active (hp : Peak c n a) (hn : 0 < n) : yang c a n = 0 :=
  le_antisymm (hp.good.inequalities n)
    (hp.cannot_raise hn hp.good (fun _ hi => hp.good.mono hi.le))

lemma Peak.unique (hc : 0 < c) (hp : Peak c n a) (hb : Relaxed c b)
    (he : a n = b n) (i : ℕ) (hi : i ≤ n) : a i = b i := by
  rcases hi.eq_or_lt with rfl | hi
  · exact he
  by_contra hx
  obtain ⟨η,hη,hh⟩ := strict_mid hc hp.good hb hx
  have hm := mid_relaxed hc hp.good hb
  have hm' : mid a b n = a n := by unfold mid; rw [he]; ring
  have hn := hp.cannot_raise (Nat.zero_lt_of_lt hi) hm
    (fun _ hj => (hm.mono hj.le).trans_eq hm')
  rw [← hm',cost_eq] at hn
  exact (not_lt.mpr hn) ((hh n hi).trans_lt (neg_neg_of_pos hη))

lemma Peak.floor (hc : 0 < c) (hp : Peak c n a) (hn : 0 < n) :
    1+c ≤ a n := by
  have hs : ladder c 1 = 1+c := by
    have hh := ladder_step c 1
    norm_num [jump,gap] at hh
    linarith
  rw [← hs]
  exact ((ladder_strict hc).monotone hn).trans (hp.upper _ (relax (ladder_admissible hc)))

end Window

end FlatContainers.Yang
end
