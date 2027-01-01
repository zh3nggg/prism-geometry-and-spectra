import Gpt.YangDimensionCenter
import Gpt.YangDimensionWeyl

/-!
A finite-dimensional linear optimization with an exact one-sided guarantee.
Even a non-maximizing feasible prefix provides a lower bound.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {N : ℕ} {K : ℝ} {F : ℕ → ℕ → ℝ}

def estimate (c : ℝ) (a : ℕ → ℝ) (n : ℕ) := (2+c)/2*readout c a n

structure Leader (c : ℝ) (N : ℕ) (a : ℕ → ℝ) : Prop where
  good : Relaxed c a
  maximum : ∀ b : ℕ → ℝ, Relaxed c b → readout c b N ≤ readout c a N

lemma leader_exists (hc : 0 < c) (n : ℕ) : ∃ a, Leader c n a := by
  have ht : Continuous (fun a : ℕ → ℝ => readout c a n) := by
    unfold readout prefixSum
    fun_prop
  obtain ⟨a,ha,hh⟩ := (domain_compact hc).exists_isMaxOn
    (show (domain c).Nonempty from ⟨_,relax (ladder_admissible hc)⟩) ht.continuousOn
  exact ⟨a,ha,fun b hb => hh hb⟩

lemma readout_pos (ha : Relaxed c a) (hn : 0 < n) :
    0 < readout c a n := div_pos (prefix_pos ha.pos hn) (by positivity)

lemma readout_eq (ha : Relaxed c a) (hc : 0 < c) (hu : c ≤ 1) (hN : 0 < N)
    (hi : N ≤ n) : readout c a N ≤ readout c (lift c a N) n := by
  induction n,hi using Nat.le_induction with
  | base => rw [readout,readout,agrees_sum]
  | succ i hi ih =>
    refine ih.trans (increases hc hu (lifted ha N) (hN.trans_le hi) ?_).le
    cases i with
    | zero => omega
    | succ i =>
      rw [chosen c a hi]
      exact le_max_right _ _

lemma consequence (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a)
    (hN : 0 < N) (hi : N ≤ n) (hb : Leader c n b) :
    readout c a N ≤ readout c b n :=
  (readout_eq ha hc hu hN hi).trans (hb.maximum _ (lifted ha N))

lemma improve (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a)
    (hn : 0 < n) (h : n < N) (hb : Leader c N b) :
    readout c a n < readout c b N := by
  have he : readout c a n = readout c (lift c a n) n := by
    rw [readout,readout,agrees_sum]
  rw [he]
  refine lt_of_lt_of_le (increases hc hu (lifted ha n) hn ?_)
    (consequence hc hu (lifted ha n) (Nat.succ_pos n) h hb)
  cases n with
  | zero => omega
  | succ n => rw [chosen c a le_rfl]; exact le_max_right _ _

lemma readout_limit (hc : 0 < c) (ha : Relaxed c a) :
    ∃ L, law c a L ∧ Tendsto (estimate c a) atTop (𝓝 L) := by
  obtain ⟨⟨G,_,hg,he⟩,_⟩ := ha.feasible.unshifted hc
  obtain ⟨g,_,hz,ht⟩ := ha.feasible.asymptotics hc
  have hh := tendsto_nhds_unique hz he
  subst g
  refine ⟨coefficient c G,ht,?_⟩
  have hw := (ha.feasible.prefix_limit hc hg).div (remove_shift (c/2) 1) one_ne_zero
  rw [div_one] at hw
  apply (hw.const_mul ((2+c)/2)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,estimate,readout,inverse_scale hn]
  field_simp

theorem certificate_lower (hc : 0 < c) (hu : c ≤ 1) (ha : Best c a K)
    (hb : Relaxed c b) (hN : 0 < N) : estimate c b N ≤ K := by
  obtain ⟨L,hl,ht⟩ := readout_limit hc (lifted hb N)
  refine le_trans ?_ (ha.greatest _ (lifted hb N) _ hl)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop N] with i hi
  exact mul_le_mul_of_nonneg_left (readout_eq hb hc hu hN hi) (by positivity)

theorem strict_lower (hc : 0 < c) (hu : c ≤ 1) (ha : Best c a K)
    (hb : Relaxed c b) (hN : 0 < N) : estimate c b N < K := by
  obtain ⟨y,hy⟩ := leader_exists hc (N+1)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (improve hc hu hb hN (Nat.lt_succ_self N) hy) (by positivity))
      (certificate_lower hc hu ha hy.good (Nat.succ_pos N))

theorem estimate_limit (hc : 0 < c) (hu : c ≤ 1) (ha : Best c a K)
    (hf : ∀ i, Leader c i (F i)) : Tendsto (fun n => estimate c (F n) n) atTop (𝓝 K) := by
  obtain ⟨L,hl,ht⟩ := readout_limit hc (relax ha.good)
  have he := tendsto_nhds_unique ha.limit hl
  subst L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun i => mul_le_mul_of_nonneg_left
      ((hf i).maximum _ (relax ha.good)) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact certificate_lower hc hu ha (hf n).good hn

end Certificate

end FlatContainers.Yang
end
