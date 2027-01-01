import Gpt.YangDimensionPotential

/-! The finite functional is a regular summation method, with a precise
converse when the functional stabilizes on the tail. -/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Weight

variable (w : Weight c) {L : ℝ}

lemma q_zero (hc : 0 < c) : Tendsto w.q atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun i => (w.pos i).le) ?_
    tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht : (n:ℝ) ≤ prefixSum (ladder c) n := by
    calc
      _ = ∑ _ ∈ range n, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun i _ => by
        simpa using (ladder_strict hc).monotone (Nat.zero_le i))
  have h := w.probe_ladder n
  unfold probe at h
  have hs := mul_le_mul_of_nonneg_left ht (w.pos n).le
  have hb : 0 ≤ prefixSum (ladder c) n := (Nat.cast_nonneg _).trans ht
  rw [← one_div,le_div_iff₀ (by positivity)]
  linarith only [h,hs,mul_nonneg (w.pos (n+1)).le hb,
    mul_pos (w.pos n) (ladder_pos hc n)]

lemma probe_order (hc : 0 < c) (h : ∀ᶠ n in atTop, a n ≤ x*ladder c n)
    (hx : x < L) : ∀ᶠ n in atTop, w.probe a n < L := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let C := prefixSum a N - x*prefixSum (ladder c) N
  have hh (n : ℕ) (hn : N ≤ n) :
      prefixSum a n ≤ x*prefixSum (ladder c) n + C := by
    induction n, hn using Nat.le_induction with
    | base => unfold C; linarith
    | succ i hi ih =>
      rw [prefixSum_succ, prefixSum_succ]
      linarith only [ih,hN i hi]
  have ht : Tendsto (fun n => (w.q n + w.q (n+1))*C) atTop (𝓝 0) := by
    simpa only [zero_add,zero_mul,Function.comp_def] using
      ((w.q_zero hc).add ((w.q_zero hc).comp (tendsto_add_atTop_nat 1))).mul_const C
  filter_upwards [eventually_ge_atTop N,ht.eventually (eventually_lt_nhds (sub_pos.mpr hx))]
    with n hn he
  change (w.q n + w.q (n+1))*C < L-x at he
  have heq := congrArg (fun y : ℝ => y*x) (w.probe_ladder n)
  unfold probe at heq ⊢
  linarith only [he,heq,mul_le_mul_of_nonneg_left (hh n hn)
    (add_pos (w.pos n) (w.pos (n+1))).le,mul_le_mul_of_nonneg_left (hN n hn) (w.pos n).le]

lemma probe_tendsto (hc : 0 < c)
    (h : Tendsto (fun n => a n / ladder c n) atTop (𝓝 L)) :
    Tendsto (w.probe a) atTop (𝓝 L) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro l hl
    obtain ⟨x,hx,hx'⟩ := exists_between hl
    have hh : ∀ᶠ n in atTop, -a n ≤ -x*ladder c n := by
      filter_upwards [h.eventually (eventually_gt_nhds hx')] with n hn
      simpa only [neg_mul,neg_le_neg_iff] using
        ((lt_div_iff₀ (ladder_pos hc n)).mp hn).le
    filter_upwards [w.probe_order hc (a := fun i => -a i) hh (neg_lt_neg hx)] with n hn
    simp only [probe,prefixSum,sum_neg_distrib] at hn ⊢
    linarith only [hn]
  · intro l hl
    obtain ⟨x,hx,hx'⟩ := exists_between hl
    apply w.probe_order hc _ hx'
    filter_upwards [h.eventually (eventually_lt_nhds hx)] with n hn
    exact ((div_lt_iff₀ (ladder_pos hc n)).mp hn).le

theorem restrict_tail (hk : ∀ i ≥ m, w.probe a i = L) (n : ℕ) (hn : m ≤ n) :
    |prefixSum a n-L*prefixSum (ladder c) n| ≤
      |prefixSum a m-L*prefixSum (ladder c) m| := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    let D (j : ℕ) := prefixSum a j - L*prefixSum (ladder c) j
    have H : w.q i * D (i+1) = -(w.q (i+1) * D i) := by
      have hh := hk i hi
      have hr := congrArg (fun y : ℝ => y*L) (w.probe_ladder i)
      unfold probe at hh hr
      unfold D
      rw [prefixSum_succ,prefixSum_succ]
      linarith only [hh,hr]
    have he := congrArg abs H
    rw [abs_mul,abs_neg,abs_mul,abs_of_pos (w.pos i),abs_of_pos (w.pos (i+1))] at he
    apply le_trans _ ih
    apply le_of_mul_le_mul_left _ (w.pos i)
    rw [show w.q i*|D (i+1)| = _ from he]
    exact mul_le_mul_of_nonneg_right (w.drop i).le (abs_nonneg _)

theorem tail_limit (hc : 0 < c) (hk : ∀ i ≥ m, w.probe a i = L) :
    Tendsto (fun n => a n / ladder c n) atTop (𝓝 L) := by
  let B := |prefixSum a m-L*prefixSum (ladder c) m|
  have hh (n : ℕ) (hn : m ≤ n) : |a n-L*ladder c n| ≤ 2*B := by
    have h₀ := abs_le.mp (w.restrict_tail hk n hn)
    have h₁ := w.restrict_tail hk (n+1) (by omega)
    rw [prefixSum_succ,prefixSum_succ] at h₁
    have h₂ := abs_le.mp h₁
    unfold B
    exact abs_le.mpr ⟨by linarith only [h₀.2,h₂.1],by linarith only [h₀.1,h₂.2]⟩
  have ht : Tendsto (fun n => 2*B/ladder c n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ladder_admissible hc).unbounded
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Real.dist_eq,div_sub' (ladder_pos hc n).ne',mul_comm (ladder c n) L,abs_div,abs_of_pos (ladder_pos hc n)]
  exact div_le_div_of_nonneg_right (hh n hn) (ladder_pos hc n).le

end Weight

end FlatContainers.Yang
end
