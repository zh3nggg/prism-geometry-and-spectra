import Gpt.YangDimensionLimits

/-! The reference sequence has a strictly positive coefficient. -/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

lemma lower_power {t : ℝ} (ht : 1 ≤ t) (hn : 0 < n) :
    (n:ℝ)*(↑n+1+t)^t ≤ ((n:ℝ)+t)*((n:ℝ)+t)^t := by
  have hp := zero_lt_one.trans_le ht
  have he : -1 ≤ -(1/(n+1+t)) := by
    rw [neg_le_neg_iff,div_le_iff₀ (by positivity)]
    linarith only [hp,Nat.cast_nonneg (α := ℝ) n]
  have h := one_add_mul_self_le_rpow_one_add he ht
  have hr : 1+t*(-(1/(n+1+t))) = (n+1)/(n+1+t) := by
    field_simp
    ring
  have hq : (1:ℝ)+ -(1/(n+1+t)) = (n+t)/(n+1+t) := by
    field_simp
    ring
  rw [hr,hq,Real.div_rpow (by positivity) (by positivity)] at h
  have hl : (n:ℝ)/(n+t) ≤ (n+1)/(n+1+t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hp]
  have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp (hl.trans h)
  exact hh.trans (mul_comm _ _).le

def referenceFloor (c : ℝ) := 1/(1+(1+c/2))^(1+c/2)

lemma floor_pos (hc : 0 < c) : 0 < referenceFloor c := by
  unfold referenceFloor; positivity

lemma prefix_ladder (hc : 0 < c) (n : ℕ) :
    (1+c/2)*prefixSum (ladder c) n ≤ n*ladder c n := by
  have he := ladder_residual c n
  unfold residual at he
  have hh := (ladder_strict hc).monotone (Nat.sub_le n 1)
  linarith only [he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]

lemma mass_lower (hc : 0 < c) (hn : 0 < n) :
    referenceFloor c * ((n:ℝ)+(1+c/2))^(1+c/2) ≤ prefixSum (ladder c) n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : (0:ℝ) < (1+(1+c/2))^(1+c/2) := by positivity
    simp only [Nat.cast_one,referenceFloor,div_mul_cancel₀ _ he.ne']
    simp [prefixSum]
  | succ n hn ih =>
    have hx : (0:ℝ) < n := by positivity
    rw [prefixSum_succ,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ hx
    have hh := lower_power (show 1 ≤ 1+c/2 by linarith) hn
    linarith only [mul_le_mul_of_nonneg_left hh (floor_pos hc).le,
      mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ n+(1+c/2) by positivity),prefix_ladder hc n]

lemma reference_positive (hc : 0 < c) (hn : 0 < n) :
    referenceFloor c ≤ normalized c (ladder c) n := by
  have hp := prefix_pos (ladder_pos hc) hn
  have hs : (n:ℝ)^(1+c/2) ≤ ((n:ℝ)+(1+c/2))^(1+c/2) :=
    Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (by positivity))
      (by positivity)
  have he := (mul_le_mul_of_nonneg_left hs (floor_pos hc).le).trans (mass_lower hc hn)
  rw [inverse_scale hn] at he
  rw [normalized,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [he,prefix_ladder hc n,mul_pos hc hp]

def law (c : ℝ) (a : ℕ → ℝ) (x : ℝ) :=
  Tendsto (normalized c a) atTop (𝓝 x)

theorem reference_law (hc : 0 < c) : ∃ K, 0 < K ∧ law c (ladder c) K := by
  obtain ⟨G,_,_,ht⟩ := (feasible (ladder_admissible hc)).asymptotics hc
  refine ⟨coefficient c G,lt_of_lt_of_le (floor_pos hc) ?_,ht⟩
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn using reference_positive hc hn

lemma law_ratio {K : ℝ} (_hc : 0 < c) (hK : 0 < K) (hr : law c (ladder c) K)
    (ht : law c a x) :
    Tendsto (fun n => a n / ladder c n) atTop (𝓝 (x/K)) := by
  unfold law at ht hr
  apply (ht.div hr hK.ne').congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold normalized
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (show (0:ℝ) < n by positivity) (c/2)).ne' (a n) (ladder c n)

theorem relative_convergence (hc : 0 < c) (ha : Admissible c a) :
    ∃ L, Tendsto (fun n => a n / ladder c n) atTop (𝓝 L) := by
  obtain ⟨K,hK,hr⟩ := reference_law hc
  obtain ⟨G,_,_,ht⟩ := (feasible ha).asymptotics hc
  exact ⟨_,law_ratio hc hK hr (x := coefficient c G) ht⟩

end Energy

end FlatContainers.Yang
end
