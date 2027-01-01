import Gpt.YangDimensionExchange
import Gpt.YangDimensionTransfer
import Gpt.YangDimensionMidpoint

/-!
A maximizer cannot have a uniformly slack tail. Taking the midpoint
of different maximizers would produce just such a tail.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

variable {N : ℕ} {η K : ℝ}

lemma transfer_safe (ha : Raw c a) (hN : 0 < N) (hm : N ≤ m)
    (hη : 0 < η) (hs : ∀ i ≥ N, yang c a i ≤ -η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Raw c (fun i => (1-t)⁻¹ * transfer a N m t i) := by
  have cont (i : ℕ) : Continuous (fun t => yang c (transfer a N m t) i) :=
    (continuous_yang c i).comp (transfer_continuous a N m)
  have he : ∀ᶠ t : ℝ in 𝓝 0,
      ∀ i ∈ Set.Icc N m, yang c (transfer a N m t) i < 0 := by
    apply (eventually_all_finite (Set.finite_Icc N m)).2
    intro i hi
    refine ((cont i).tendsto (0 : ℝ)).eventually (eventually_lt_nhds (b := 0) ?_)
    simpa only [transfer_zero] using (hs i hi.1).trans_lt (neg_neg_of_pos hη)
  have ht : ∀ᶠ t : ℝ in 𝓝 0,
      yang c (transfer a N m t) (m+1) < yang c a (m+1) + η := by
    refine ((cont (m+1)).tendsto (0 : ℝ)).eventually (eventually_lt_nhds (b := yang c a (m+1) + η) ?_)
    simpa using hη
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht₀,he',ht',ht₁⟩ :=
    (hp.and ((he.and (ht.and (eventually_lt_nhds zero_lt_one))).filter_mono
      nhdsWithin_le_nhds)).exists
  have h₀ : 0 < 1-t := sub_pos.mpr ht₁
  refine ⟨t,ht₀,ht₁,?_,?_⟩
  · simp [transfer,hN,ha.start,h₀.ne']
  intro n
  rw [rescale]
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
  rcases lt_or_ge n N with hn | hn
  · rw [transfer_first _ _ _ hn]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (ha.inequalities n)
  rcases le_or_gt n m with hi | hi
  · exact (he' n ⟨hn,hi⟩).le
  linarith only [ht',transfer_delta c a t hm hi,hs n hn]

lemma Optimal.no_uniform_slack (ha : Optimal c a K) (hN : 0 < N)
    (hη : 0 < η) (hs : ∀ i ≥ N, yang c a i ≤ -η) : False := by
  have hm : N ≤ N := le_rfl
  obtain ⟨t,ht,ht',he⟩ := transfer_safe ha.good hN hm hη hs
  have hh : law c (fun i => (1-t)⁻¹*transfer a N N t i) ((1-t)⁻¹*K) := by
    have hu := ha.limit
    unfold law normalized at hu ⊢
    apply (hu.const_mul (1-t)⁻¹).congr'
    filter_upwards [eventually_ge_atTop (N+1)] with i hi
    rw [transfer_rest _ _ hm hi,mul_div_assoc]
  have hb := ha.greatest _ he _ hh
  rw [inv_mul_le_iff₀ (sub_pos.mpr ht')] at hb
  linarith only [hb,mul_pos ht ha.positive]

theorem Optimal.unique (hc : 0 < c) (ha : Optimal c a K)
    (hb : Raw c b) (ht : law c b K) : b = a := by
  by_contra hn
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn

  obtain ⟨η,hη,hs⟩ := strict_raw hc hb ha.good hk
  have hm := mid_raw hc hb ha.good
  have hl := mid_law ht ha.limit
  have he : Optimal c (mid b a) K := ⟨ha.positive,hm,hl,ha.greatest⟩
  exact he.no_uniform_slack (Nat.succ_pos k) hη hs

theorem Optimal.ordered (hc : 0 < c) (ha : Optimal c a K) : Monotone a := by
  apply monotone_nat_of_le_succ
  intro i
  by_contra! h
  have he := ha.unique hc (ha.good.exchange hc h) (law_exchange ha.limit i)
  exact h.ne ((left_value a i).symm.trans (congrFun he i))

structure Best (c : ℝ) (a : ℕ → ℝ) (K : ℝ) : Prop where
  positive : 0 < K
  good : Admissible c a
  limit : law c a K
  extremal : Optimal c a K

lemma Best.greatest (ha : Best c a K) (b : ℕ → ℝ) (hb : Relaxed c b)
    (x : ℝ) (ht : law c b x) : x ≤ K :=
  ha.extremal.greatest b hb.raw x ht

theorem Best.unique (hc : 0 < c) (ha : Best c a K) (hb : Admissible c b)
    (ht : law c b K) : b = a :=
  ha.extremal.unique hc (relax hb).raw ht

theorem best_exists (hc : 0 < c) : ∃ a K, Best c a K := by
  obtain ⟨a,K,ha⟩ := optimal_exists hc
  have hh : Relaxed c a := ⟨ha.good.start,ha.ordered hc,ha.good.inequalities⟩
  exact ⟨a,K,ha.positive,admissible_of_law hc hh ha.positive ha.limit,ha.limit,ha⟩

end Energy

end FlatContainers.Yang
end
