import Gpt.YangDimensionCalculus

/-!
A symmetric, shifted energy quotient. It keeps the cancellation
of the terms of order 1/n in the exact growth factor.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {N : ℕ} {u K s : ℝ}

def normalizer (c : ℝ) (n : ℕ) :=
  n * ((n:ℝ)-1/2)^((1+c)/2) * ((n:ℝ)+1/2)^((1+c)/2)

lemma half_lt (hn : 0 < n) : (1:ℝ)/2 < n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma normalizer_pos (hn : 0 < n) (c : ℝ) : 0 < normalizer c n := by
  have hp := sub_pos.mpr (half_lt hn)
  unfold normalizer
  positivity

lemma factor_bound (hc : 0 < c) (hu : c ≤ 1) (hn : 0 < n) :
    1+(1+c)/((n:ℝ)-c/2) ≤ (((n:ℝ)+1+1/2)/(n-1/2))^((1+c)/2) := by
  have hp := half_lt hn
  have hv : 0 < (n:ℝ)+1/2 := by positivity
  have hz : 0 < (n:ℝ)-c/2 := by linarith
  have ht := odd_power (x := 1/((n:ℝ)+1/2)) (s := (1+c)/2)
    (by positivity) (by rw [div_lt_iff₀ hv]; linarith) (by positivity) (by linarith)
  have he : 0 < (1:ℝ)-(1+c)/2*(1/((n:ℝ)+1/2)) := by
    rw [← div_eq_mul_one_div,sub_pos,div_lt_iff₀ hv]
    linarith
  have hd : 0 < (1:ℝ)-1/((n:ℝ)+1/2) := by
    rw [sub_pos,div_lt_iff₀ hv]
    linarith
  have hw := sub_pos.mpr hp
  have hzz : 0 < (n:ℝ)*2-c := by linarith
  have hwz : 0 < (n:ℝ)*2-1 := by linarith
  convert! ht using 1
  · rw [eq_div_iff he.ne']
    field_simp [hzz.ne']
    ring
  congr 1
  rw [eq_div_iff hd.ne']
  field_simp [hwz.ne']
  ring

lemma lift_factor (hc : 0 < c) (hu : c ≤ 1) (hn : 0 < n) :
    ((n:ℝ)+1)*(1+(1+c)/((n:ℝ)-c/2))*((n:ℝ)-1/2)^((1+c)/2)*
      ((n:ℝ)+1/2)^((1+c)/2) ≤ normalizer c (n+1) := by
  have hz := sub_pos.mpr (half_lt hn)
  have he := factor_bound hc hu hn
  rw [Real.div_rpow (by positivity) hz.le,le_div_iff₀ (by positivity)] at he
  rw [normalizer,Nat.cast_succ,show (n:ℝ)+1-1/2 = n+1/2 by ring]
  convert! mul_le_mul_of_nonneg_left he
    (show 0 ≤ ((n:ℝ)+1)*((n:ℝ)+1/2)^((1+c)/2) by positivity) using 1
  ring

lemma strong_step (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hn : 0 < n) :
    energy c a (n+1)/normalizer c (n+1) ≤ energy c a n/normalizer c n := by
  have hp : 0 < (n:ℝ)-c/2 := by linarith only [hu,half_lt hn]
  have ht := ha.feasible.spread_nonnegative n
  unfold spread at ht
  have hh : energy c a (n+1)*n ≤
      energy c a n*((n:ℝ)+1)*(1+(1+c)/((n:ℝ)-c/2)) := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc (energy c a n * _),add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [square_step c a n,mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) ht,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (sq_nonneg ((2*n-c)*a n-(2+c)*prefixSum a n))]
  rw [div_le_div_iff₀ (normalizer_pos (Nat.succ_pos n) c) (normalizer_pos hn c)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lift_factor hc hu hn)
    (ha.feasible.bound_energy hc n))
  simp only [normalizer,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by
    have := sub_pos.mpr (half_lt hn)
    positivity)) (by positivity)

lemma strong_order (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hm : 0 < m) (hi : m ≤ n) :
    energy c a n/normalizer c n ≤ energy c a m/normalizer c m := by
  induction n,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (strong_step hc hu ha (hm.trans_le hk)).trans ih

lemma normalizer_limit (c : ℝ) :
    Tendsto (fun n : ℕ => normalizer c n/(n:ℝ)^(2+c)) atTop (𝓝 1) := by
  have hh := (remove_shift ((1+c)/2) (-(1/2))).mul (remove_shift ((1+c)/2) (1/2))
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← sub_eq_add_neg,normalizer,
    show 2+c = ((1+c)/2+(1+c)/2)+1 by ring,Real.rpow_add_one (by positivity),
    Real.rpow_add (by positivity)]
  field_simp

lemma sharp_prefix (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hk : law c a K)
    (hn : 0 < n) :
    2*c*K^2/((1+c)*(2+c)) ≤ energy c a n/normalizer c n := by
  obtain ⟨⟨G,hG,hg,he⟩,_⟩ := ha.feasible.unshifted hc
  obtain ⟨g,_,hz,ht⟩ := ha.feasible.asymptotics hc
  have hh := tendsto_nhds_unique hz he
  subst g
  have hx := tendsto_nhds_unique hk ht
  have hy : 2*c*K^2/((1+c)*(2+c)) = G := by
    rw [hx,coefficient,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  rw [hy]
  have hw := hg.div (normalizer_limit c) one_ne_zero
  rw [div_one] at hw
  apply le_of_tendsto hw
  filter_upwards [eventually_ge_atTop n] with i hi
  have hi' : (0:ℝ) < i := (Nat.cast_pos.mpr hn).trans_le (Nat.cast_le.mpr hi)
  rw [Pi.div_apply,div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hi' _).ne']
  exact strong_order hc hu ha hn hi

end Certificate

end FlatContainers.Yang
end
