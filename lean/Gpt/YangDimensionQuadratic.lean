import Gpt.YangDimensionContinue

/-!
A continuum lower coefficient from a single finite prefix.
No optimality or tightness of the input prefix is required.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {N : ℕ} {u K s : ℝ}

def buffer (n : ℕ) := 1 + 1/(2*(n:ℝ)^2)

lemma buffer_pos (n : ℕ) : 0 < buffer n := by unfold buffer; positivity

lemma power_pos (hn : 0 < n) (c : ℝ) : 0 < power c n := by
  unfold power
  positivity

lemma buffer_step (hc : 0 < c) (hu : c ≤ 1) (hn : 0 < n) :
    power c (n+1) ≤ power c n*buffer n*(1+(2+c)/(2*n)) := by
  have hp : (0:ℝ) < n := by positivity
  have he : (n:ℝ)+1 = (1+1/(n:ℝ))*n := by field_simp
  have hb := rpow_one_add_lt_one_add_mul_self
    (show (-1:ℝ) ≤ 1/(n:ℝ) by linarith only [one_div_pos.mpr hp])
    ((one_div_pos.mpr hp).ne') (half_pos hc) (show c/2 < 1 by linarith)
  rw [power,power,Nat.cast_succ,he,Real.mul_rpow (by positivity) hp.le,
    mul_comm _ ((n:ℝ)^(1+c/2)),mul_assoc ((n:ℝ)^(1+c/2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_comm (1:ℝ) (c/2),Real.rpow_add_one (by positivity),
    mul_comm ((1+1/(n:ℝ))^(c/2))]
  have hh := mul_le_mul_of_nonneg_left hb.le (show 0 ≤ 1+1/(n:ℝ) by positivity)
  refine le_trans hh ?_
  rw [buffer]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu hp.le,hp,hc]

lemma from_power (hc : 0 < c) (ha : Best c a K) (hb : Raw c b)
    (h : ∀ i ≥ N, x*power c i ≤ prefixSum b i) :
    (2+c)/2*x ≤ K := by
  obtain ⟨⟨G,_,hg,he⟩,_⟩ := (hb.feasible hc).unshifted hc
  obtain ⟨g,_,hz,ht⟩ := (hb.feasible hc).asymptotics hc
  have hh := tendsto_nhds_unique hz he
  subst g
  refine le_trans ?_ (ha.extremal.greatest b hb _ ht)
  rw [coefficient]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ge_of_tendsto ((hb.feasible hc).prefix_limit hc hg)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with i hi hp
  exact (le_div_iff₀ (power_pos hp _)).mpr (h i hi)

def guess (c : ℝ) (N : ℕ) (u : ℝ) := (2+c)/2*(u/power c N)

theorem fast_lower (hc : 0 < c) (hu : c ≤ 1) (ha : Best c a K)
    (hb : Relaxed c b) (hN : 0 < N) : guess c N (prefixSum b N)/buffer N ≤ K := by
  let t := lift c b N
  have ht : Relaxed c t := lifted hb N
  have he : prefixSum t N = prefixSum b N := agrees_sum c b N
  have hd : center c N (prefixSum t N) ≤ t N := by
    dsimp [t]
    cases N with
    | zero => omega
    | succ n => rw [chosen c b le_rfl]; exact le_max_right _ _
  let x := prefixSum b N / power c N / buffer N
  have h₀ := prefix_pos hb.pos hN
  have hp := power_pos hN c
  have hz := buffer_pos N
  have hx : 0 ≤ x := by unfold x; positivity
  have hq : x*(power c N*buffer N) = prefixSum b N := by
    unfold x
    field_simp
  rw [guess,mul_div_assoc]
  apply from_power hc ha (splice_good ht N) (N := N)
  refine fun i hi => propagate hc hu hN hx ?_ ?_ hi
  · rw [splice_sum ht (Nat.le_succ N),he]
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le
      (show 1 ≤ buffer N by unfold buffer; exact le_add_of_nonneg_right (by positivity))) hx).trans_eq hq
  rw [splice_sum ht le_rfl,prefixSum_succ,he]
  refine le_trans (mul_le_mul_of_nonneg_left (buffer_step hc hu hN) hx) ?_
  rw [← mul_assoc,hq,mul_add,mul_one]
  rw [center,he] at hd
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) hd)
  field_simp

end Certificate

end FlatContainers.Yang
end
