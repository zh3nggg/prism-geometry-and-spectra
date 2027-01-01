import Gpt.YangDimensionScale
import Gpt.YangDimensionDecay

/-! Dissipation and the normalized spectral coefficient. -/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

lemma large (c : ℝ) : ∀ᶠ n : ℕ in atTop, shift c < n :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)

lemma remove_shift (p k : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+k)^p/(n:ℝ)^p) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => k/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => 1+k/(n:ℝ)) atTop (𝓝 1) := by
    simpa using ht.const_add 1
  have hv : Tendsto (fun n : ℕ => (1+k/(n:ℝ))^p) atTop (𝓝 1) := by
    simpa using hu.rpow_const (p := p) (Or.inl one_ne_zero)
  apply hv.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-k)),
    eventually_gt_atTop 0] with n hn hn'
  rw [← Real.div_rpow (by linarith : 0 ≤ (n:ℝ)+k) (by positivity)]
  congr 1
  field_simp

namespace Feasible

variable (ha : Feasible c a)
include ha

theorem shifted (hc : 0 < c) : (∃ G, 0 ≤ G ∧ Tendsto (normEnergy c a) atTop (𝓝 G)) ∧
    Tendsto (defect c a) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := (large c).exists
  have hp : 0 < N := by exact_mod_cast (shift_pos hc).trans hN
  let K := 2*(1+c)*((2+c)+cost c)
  have hk : 0 ≤ K := by
    have := cost_pos hc
    unfold K
    positivity
  have he (n : ℕ) (hn : N ≤ n) : shift c < n :=
    hN.trans_le (by exact_mod_cast hn)
  refine Dissipation.limits hp (mul_nonneg hk (ha.norm_nonneg hc hN))
    (fun n hn => ha.norm_nonneg hc (he n hn))
    (fun n hn => ha.defect_nonneg (he n hn))
    (fun n hn => ha.descent hc (he n hn)) ?_
  intro n hn
  apply (ha.increments hc (he n hn)).trans
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ha.order hc hN hn) hk) (by positivity)) _

theorem unshifted (hc : 0 < c) :
    (∃ G, 0 ≤ G ∧ Tendsto (fun n : ℕ => energy c a n/(n:ℝ)^(2+c)) atTop (𝓝 G) ∧
      Tendsto (normEnergy c a) atTop (𝓝 G)) ∧
    Tendsto (fun n : ℕ => spread c a n/(n:ℝ)^(2+c)) atTop (𝓝 0) := by
  obtain ⟨⟨G,hG,hg⟩,hd⟩ := ha.shifted hc
  refine ⟨⟨G,hG,?_,hg⟩,?_⟩
  · have hh := hg.mul (remove_shift (2+c) (-shift c))
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [large c] with n hn
    simp only [← sub_eq_add_neg]
    exact div_mul_div_cancel₀ (scale_pos hn).ne'
  · have hh := hd.mul (remove_shift (2+c) (1-shift c))
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [large c] with n hn
    rw [← add_sub_assoc,← Nat.cast_succ]
    exact div_mul_div_cancel₀ (scale_pos (later hn)).ne'

end Feasible

lemma sq_as_power (n : ℕ) (u : ℝ) :
    (u/(n:ℝ)^(1+c/2))^2 = u^2/(n:ℝ)^(2+c) := by
  rw [div_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rw [show (1+c/2)*(↑(2:ℕ):ℝ) = 2+c by norm_num; ring]

lemma inverse_scale (hn : 0 < n) :
    (n:ℝ)^(1+c/2) = n*(n:ℝ)^(c/2) := by
  rw [Real.rpow_add (by positivity), Real.rpow_one]

namespace Feasible

variable (ha : Feasible c a)
include ha

lemma small_limit (hc : 0 < c) :
    Tendsto (fun n : ℕ => slopeError c a n/(n:ℝ)^(1+c/2)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (slopeError c a n/(n:ℝ)^(1+c/2))^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) ?_ (ha.unshifted hc).2
    intro n
    rw [sq_as_power]
    exact div_le_div_of_nonneg_right (ha.small _) (by positivity)
  have he := hh.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at he
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq,sub_zero] using he

lemma prefix_limit (hc : 0 < c)
    (hg : Tendsto (fun n : ℕ => energy c a n/(n:ℝ)^(2+c)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => prefixSum a n/(n:ℝ)^(1+c/2)) atTop
      (𝓝 (Real.sqrt (2*(1+c)*x/(c*(2+c))))) := by
  have hh : Tendsto (fun n : ℕ => (prefixSum a n/(n:ℝ)^(1+c/2))^2) atTop
      (𝓝 (2*(1+c)*x/(c*(2+c)))) := by
    have hh := ((hg.const_mul (2*(1+c))).sub (ha.unshifted hc).2).div_const (c*(2+c))
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sq_as_power,spread]
    field_simp
    ring
  apply hh.sqrt.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Real.sqrt_sq (div_nonneg (prefix_pos ha.pos hn).le (by positivity))

end Feasible

def coefficient (c : ℝ) (x : ℝ) :=
  (2+c)/2*Real.sqrt (2*(1+c)*x/(c*(2+c)))

def normalized (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  a n/(n:ℝ)^(c/2)

/-- Existence of the coefficient follows from positivity and the numerical
inequalities. No monotonicity or a priori Weyl law is assumed. -/
theorem Feasible.asymptotics (ha : Feasible c a) (hc : 0 < c) :
    ∃ G, 0 ≤ G ∧ Tendsto (normEnergy c a) atTop (𝓝 G) ∧
      Tendsto (normalized c a) atTop (𝓝 (coefficient c G)) := by
  obtain ⟨⟨G,hG,hg,he⟩,_⟩ := ha.unshifted hc
  refine ⟨G,hG,he,?_⟩
  have hh := ((ha.small_limit hc).add
    ((ha.prefix_limit hc hg).const_mul (2+c))).div_const 2
  rw [zero_add, mul_div_right_comm] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold slopeError normalized
  rw [inverse_scale hn]
  have hp : (0:ℝ) < (n:ℝ) ^ (c/2) := by positivity
  field_simp
  ring

end Energy

end FlatContainers.Yang
end
