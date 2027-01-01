import Gpt.YangDimensionRaw

/-!
A one-step rational estimate for the Cheng–Yang energy. It gives a
uniform upper certificate at every rank strictly larger than c/2.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {K : ℝ}

lemma raw_step (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    2*n*energy c a (n+1) - 2*((n:ℝ)+1)*energy c a n =
      c*(2+c)*prefixSum a n ^ 2 - slopeError c a n ^ 2 + 2*c*n*a n ^ 2 := by
  rw [energy,energy,prefixSum_succ,sum_range_succ,slopeError]
  push_cast
  ring

lemma square_step (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    (2*n*energy c a (n+1) - 2*((n:ℝ)+1)*energy c a n)*(n-c/2) =
      c*(2+c)*prefixSum a n ^ 2*(n+1) -
      n*((2*n-c)*a n-(2+c)*prefixSum a n)^2 := by
  rw [raw_step,slopeError]
  ring

def weight (c : ℝ) (n : ℕ) := n*((n:ℝ)-c/2)^(1+c)

lemma weight_pos (hn : c/2 < (n:ℝ)) (hc : 0 < c) : 0 < weight c n := by
  have hh := sub_pos.mpr hn
  have he := (half_pos hc).trans hn
  unfold weight
  positivity

lemma weight_math (hc : 0 < c) (hn : c/2 < (n:ℝ)) :
    ((n:ℝ)+1)*(1+(1+c)/((n:ℝ)-c/2))*((n:ℝ)-c/2)^(1+c) ≤ weight c (n+1) := by
  have hp := sub_pos.mpr hn
  have hh := one_add_mul_self_le_rpow_one_add
    (show (-1:ℝ) ≤ 1/((n:ℝ)-c/2) by linarith only [one_div_pos.mpr hp])
    (show (1:ℝ) ≤ 1+c by linarith)
  have he : (n:ℝ)+1-c/2 = (1+1/((n:ℝ)-c/2))*((n:ℝ)-c/2) := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    ring
  rw [weight,Nat.cast_succ,he,Real.mul_rpow (by positivity) hp.le,← mul_assoc]
  rw [mul_one_div] at hh
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity)

lemma tight_step (hc : 0 < c) (ha : Relaxed c a) (hn : c/2 < (n:ℝ)) :
    energy c a (n+1)/weight c (n+1) ≤ energy c a n/weight c n := by
  have hp := sub_pos.mpr hn
  have ht := ha.feasible.spread_nonnegative n
  unfold spread at ht
  have hh : energy c a (n+1)*n ≤
      energy c a n*((n:ℝ)+1)*(1+(1+c)/((n:ℝ)-c/2)) := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc (energy c a n * _),add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [square_step c a n,mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) ht,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (sq_nonneg ((2*n-c)*a n-(2+c)*prefixSum a n))]
  have hl : c/2 < (↑(n+1:ℕ):ℝ) := hn.trans (by simp)
  rw [div_le_div_iff₀ (weight_pos hl hc) (weight_pos hn hc)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_math hc hn)
    (ha.feasible.bound_energy hc n))
  rw [weight,← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

lemma tight_order (hc : 0 < c) (ha : Relaxed c a) (hm : c/2 < (m:ℝ)) (hi : m ≤ n) :
    energy c a n/weight c n ≤ energy c a m/weight c m := by
  induction n,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (tight_step hc ha (hm.trans_le (Nat.cast_le.mpr hk))).trans ih

lemma weight_limit (c : ℝ) :
    Tendsto (fun n : ℕ => weight c n/(n:ℝ)^(2+c)) atTop (𝓝 1) := by
  apply (remove_shift (1+c) (-(c/2))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← sub_eq_add_neg,weight,show 2+c = (1+c)+1 by ring,
    Real.rpow_add_one (by positivity)]
  field_simp

lemma after_prefix (hc : 0 < c) (ha : Relaxed c a) (hk : law c a K)
    (hn : c/2 < (n:ℝ)) :
    2*c*K^2/((1+c)*(2+c)) ≤ energy c a n/weight c n := by
  obtain ⟨⟨G,hG,hg,he⟩,_⟩ := ha.feasible.unshifted hc
  obtain ⟨g,_,hz,ht⟩ := ha.feasible.asymptotics hc
  have hh := tendsto_nhds_unique hz he
  subst g
  have hx := tendsto_nhds_unique hk ht
  have hy : 2*c*K^2/((1+c)*(2+c)) = G := by
    rw [hx,coefficient,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  rw [hy]
  have hw := hg.div (weight_limit c) one_ne_zero
  rw [div_one] at hw
  apply le_of_tendsto hw
  filter_upwards [eventually_ge_atTop n] with i hi
  have hi' := ((half_pos hc).trans hn).trans_le (Nat.cast_le.mpr hi)
  rw [Pi.div_apply,div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hi' _).ne']
  exact tight_order hc ha hn hi

end Certificate

end FlatContainers.Yang
end
