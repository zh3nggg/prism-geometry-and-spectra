import Gpt.YangDimensionContact
import Gpt.YangDimensionBound
import Mathlib.Topology.Sequences

/-!
Comparison between moving finite optimizers and a single infinite
spectrum. Every fixed finite sample survives coordinatewise passage
to a limit. The limit argument also works for near extremizers.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Window

open Energy

variable {K t d : ℝ} {F : ℕ → ℕ → ℝ} {j : ℕ → ℕ}

def heights (c : ℝ) (F : ℕ → ℕ → ℝ) (n : ℕ) := threshold c (F n n)
def charges (c : ℝ) (F : ℕ → ℕ → ℝ) (n : ℕ) := point c n (F n n)

lemma local_bound (hc : 0 < c) (ha : Relaxed c a) (hm : m ≤ n) (ht : 1 ≤ t)
    (hu : t ≤ threshold c (a n)) :
    mean c a m t ≤ point c n (a n) := by
  have hh := ha.inequalities n
  rw [← cost_eq,complete hc] at hh
  have hy := sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (show 0 < 1+c by positivity))
  have hl := ht.trans hu
  have hv : threshold c (a n) ≤ a n :=
    (mul_lt_of_lt_one_left (ha.pos n) (share_lt hc)).le
  have hw := zero_lt_one.trans_le hl
  refine (more c a (zero_lt_one.trans_le ht) hm).trans ?_
  refine ((increasing hc ha n).monotoneOn ⟨ht,hu.trans hv⟩ ⟨hl,hv⟩ hu).trans ?_
  rw [← point_eq _ _ hw]
  exact div_le_div_of_nonneg_right ((discard _ _ _).trans hy) (by positivity)

lemma limit_under (hc : 0 < c) (hf : ∀ i, Relaxed c (F i))
    (hh : Tendsto (heights c F) atTop atTop)
    (hj : Tendsto j atTop atTop) (hs : Tendsto (F ∘ j) atTop (𝓝 b))
    (hd : Tendsto (charges c F ∘ j) atTop (𝓝 d)) : under c d b := by
  intro m t ht
  have he : Continuous (fun x : ℕ → ℝ => mean c x m t) := by
    unfold mean riesz
    fun_prop
  refine le_of_tendsto_of_tendsto (he.continuousAt.tendsto.comp hs) hd ?_
  filter_upwards [hj.eventually (eventually_ge_atTop m),
    (hh.comp hj).eventually (eventually_ge_atTop t)] with i hi hi'
  exact local_bound hc (hf _) hi ht hi'

theorem approach (hc : 0 < c) (ha : Best c a K) (hf : ∀ i, Relaxed c (F i))
    (hh : Tendsto (heights c F) atTop atTop)
    (hd : Tendsto (charges c F) atTop (𝓝 (price c K))) :
    Tendsto F atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨b,hb,u,hu,hs⟩ := (domain_compact hc).tendsto_subseq
    (x := F ∘ j) (fun _ => hf _)
  have he := hj.comp hu.tendsto_atTop
  have hx := (unique_under hc ha hb).mp (limit_under hc hf hh he hs (hd.comp he))
  subst b
  exact ⟨u,hs⟩

lemma charges_pos (hc : 0 < c) (hf : ∀ i, Relaxed c (F i))
    (hn : 0 < n) : 0 < charges c F n := by
  have hh := ratio_pos hc
  have hp := mul_pos (share_pos hc) ((hf n).pos n)
  exact div_pos (mul_pos (by positivity) (sq_pos_of_pos hh)) (Real.rpow_pos_of_pos hp _)

lemma charges_strict (hc : 0 < c) (hf : ∀ i, Peak c i (F i)) :
    StrictMono (charges c F) := by
  intro m n hm
  rcases Nat.eq_zero_or_pos m with rfl | h
  · have hh : charges c F 0 = 0 := by simp [charges,point]
    rw [hh]
    exact charges_pos hc (fun i => (hf i).good) hm
  exact (hf _).point_lt hc (hf _) h hm

lemma charges_upper (hc : 0 < c) (ha : Best c a K) (hf : ∀ i, Peak c i (F i)) (n : ℕ) :
    charges c F n ≤ price c K := by
  have h (m : ℕ) (hm : 0 < m) : charges c F m ≤ price c K :=
    ((hf m).minimizes hc hm (relax ha.good)).trans
      (knot_bound hc (relax ha.good) ha.positive ha.limit ((hf m).range hc hm).1.le m)
  exact (charges_strict hc hf (Nat.lt_succ_self n)).le.trans (h _ (Nat.succ_pos n))

lemma heights_top (hc : 0 < c) (hf : ∀ i, Peak c i (F i)) :
    Tendsto (heights c F) atTop atTop := by
  apply tendsto_atTop_mono' atTop _
    ((ladder_admissible hc).unbounded.const_mul_atTop (share_pos hc))
  exact Eventually.of_forall fun i => mul_le_mul_of_nonneg_left
    ((hf i).upper _ (relax (ladder_admissible hc))) (share_pos hc).le

theorem charges_limit (hc : 0 < c) (ha : Best c a K) (hf : ∀ i, Peak c i (F i)) :
    Tendsto (charges c F) atTop (𝓝 (price c K)) := by
  have hh (n : ℕ) := charges_upper hc ha hf n
  have hd := tendsto_atTop_ciSup (charges_strict hc hf).monotone
    (show BddAbove (Set.range (charges c F)) from
      ⟨_,by rintro _ ⟨n,rfl⟩; exact hh n⟩)
  obtain ⟨b,hb,j,hj,hs⟩ := (domain_compact hc).tendsto_subseq
    (x := F) (fun i => (hf i).good)
  have he := limit_under hc (fun i => (hf i).good) (heights_top hc hf)
    hj.tendsto_atTop hs (hd.comp hj.tendsto_atTop)
  have hu := (best_lower hc ha hb he).1
  rwa [le_antisymm (le_of_tendsto hd (Eventually.of_forall hh)) hu] at hd

theorem prefixes_tendsto (hc : 0 < c) (ha : Best c a K) (hf : ∀ i, Peak c i (F i)) :
    Tendsto F atTop (𝓝 a) :=
  approach hc ha (fun i => (hf i).good) (heights_top hc hf) (charges_limit hc ha hf)

end Window

end FlatContainers.Yang
end
