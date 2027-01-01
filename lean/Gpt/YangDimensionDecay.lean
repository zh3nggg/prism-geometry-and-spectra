import Gpt.YangDimensionLadder
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Real.Sqrt

/-!
A discrete limit lemma. A nonnegative cost decreases by at least the
defect divided by twice the index. The defect can grow at most linearly
in the logarithmic time scale. It must vanish, even without a lower
bound on its rate of decrease.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Dissipation

variable {N : ℕ} {C : ℝ} {g u : ℕ → ℝ}

lemma converges (hp : ∀ n ≥ N, 0 ≤ g n)
    (hd : ∀ n ≥ N, g (n+1) ≤ g n) :
    ∃ G, 0 ≤ G ∧ Tendsto g atTop (𝓝 G) := by
  let f (n : ℕ) := g (n+N)
  have he : Antitone f := antitone_nat_of_succ_le fun i => by
    unfold f
    rw [show i+1+N=i+N+1 by omega]
    exact hd _ (by omega)
  have hb : ∀ i, 0 ≤ f i := fun i => hp _ (by omega)
  have ht := tendsto_atTop_ciInf he ⟨0,Set.forall_mem_range.2 hb⟩
  exact ⟨_,le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hb),
    (tendsto_add_atTop_iff_nat N).mp ht⟩

def auxiliary (g u : ℕ → ℝ) (C : ℝ) (n : ℕ) :=
  u n ^ 2 + 4*C*g n + 2*C^2/n

lemma auxiliary_decreases (hn : 0 < n) (hc : 0 ≤ C)
    (hu : 0 ≤ u (n+1)) (h : g (n+1) + u n/(2*n) ≤ g n)
    (hv : u (n+1) ≤ u n + C/n) :
    auxiliary g u C (n+1) ≤ auxiliary g u C n := by
  have hp : (0:ℝ) < n := by positivity
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 2*C^2/((n:ℝ)+1) + (C/n)^2 ≤ 2*C^2/n := by
    field_simp
    linarith only [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hi)]
  have he : 2*u n*(C/n) ≤ 4*C*(g n - g (n+1)) := by
    calc
      _ = 4*C*(u n/(2*n)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
  unfold auxiliary
  rw [Nat.cast_succ]
  linarith only [hr,he,pow_le_pow_left₀ hu hv 2]

lemma eventual_decay (hN : 0 < N) (hg : ∀ n ≥ N, 0 ≤ g n)
    (hd : ∀ n ≥ N, g (n+1) + u n/(2*n) ≤ g n)
    (hl : Tendsto u atTop (𝓝 x)) (hx : 0 ≤ x) : x = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne hx (Ne.symm hn)
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((hl.eventually (eventually_gt_nhds (half_lt_self hp))).and (eventually_ge_atTop N))
  have hm' := hN.trans_le (hm m le_rfl).2
  have ht : Tendsto (fun n => -g (m+n)) atTop atTop := by
    refine harmonic_growth (x := x/(4*m)) (by positivity) ?_
    intro i
    obtain ⟨hu,hi⟩ := hm (m+i) (by omega)
    have h := hd (m+i) hi
    have hu' : x/2 < u (m+i) := hu
    have hs : (1:ℝ) ≤ m := by exact_mod_cast hm'
    have hz : (↑(m+i:ℕ) : ℝ) ≤ m*(i+1) := by
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) i)]
    calc
      _ = x/2/(2*(m*(i+1))) := by field_simp; ring
      _ ≤ u (m+i)/(2*↑(m+i:ℕ)) :=
        (div_le_div_of_nonneg_right hu'.le (by positivity)).trans
          (div_le_div_of_nonneg_left ((by positivity : 0 < x/2).le.trans hu'.le)
            (by positivity) (by linarith only [hz]))
      _ ≤ _ := by rw [← Nat.add_assoc]; linarith only [h]
  obtain ⟨k,hk⟩ := (ht.eventually (eventually_gt_atTop 0)).exists
  exact not_lt.mpr (neg_nonpos.mpr (hg (m+k) (hm _ (by omega)).2)) hk

theorem limits (hN : 0 < N) (hc : 0 ≤ C)
    (hg : ∀ n ≥ N, 0 ≤ g n) (hu : ∀ n ≥ N, 0 ≤ u n)
    (hd : ∀ n ≥ N, g (n+1) + u n/(2*n) ≤ g n)
    (hv : ∀ n ≥ N, u (n+1) ≤ u n + C/n) :
    (∃ G, 0 ≤ G ∧ Tendsto g atTop (𝓝 G)) ∧ Tendsto u atTop (𝓝 0) := by
  obtain ⟨G,hG,hg'⟩ := converges hg (fun i hi =>
    le_trans (le_add_of_nonneg_right (div_nonneg (hu i hi) (by positivity))) (hd i hi))
  have ha (n : ℕ) (hn : N ≤ n) : 0 ≤ auxiliary g u C n := by
    unfold auxiliary
    have := hg n hn
    positivity
  obtain ⟨B,_,hb⟩ := converges ha (fun i hi =>
    auxiliary_decreases (hN.trans_le hi) hc (hu _ (by omega)) (hd i hi) (hv i hi))
  have hz : Tendsto (fun n : ℕ => 2*C^2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => u n ^ 2) atTop (𝓝 (B-4*C*G)) := by
    have h := (hb.sub (hg'.const_mul (4*C))).sub hz
    rw [sub_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun i => by unfold auxiliary; ring
  have ht : Tendsto u atTop (𝓝 (Real.sqrt (B-4*C*G))) := by
    apply he.sqrt.congr'
    filter_upwards [eventually_ge_atTop N] with n hn using Real.sqrt_sq (hu n hn)
  have heq := eventual_decay hN hg hd ht (Real.sqrt_nonneg _)
  rw [heq] at ht
  exact ⟨⟨G,hG,hg'⟩,ht⟩

end Dissipation

end FlatContainers.Yang
end
