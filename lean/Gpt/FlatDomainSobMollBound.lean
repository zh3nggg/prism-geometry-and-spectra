import Gpt.FlatDomainSobMollify

/-!
Mollify a one-sided truncation. For a fixed ball the average vanishes
where the scalar is small and agrees with a translate of the raw
average where the scalar is large. The Lipschitz bound is independent
of both the radius and the truncation.
-/
noncomputable section
namespace FlatContainers.Sob.Mollify
open MeasureTheory Set Filter ContinuousLinearMap Metric
open scoped ENNReal NNReal ContDiff Topology Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {L : ℝ≥0} {C : ℝ}

lemma norm_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    {f : E → X} (hf : ∀ x, ‖f x‖ ≤ C) (x : E) :
    ‖(b.normed μ ⋆[lsmul ℝ ℝ, μ] f) x‖ ≤ C := by
  have hh : (∫ y, b.normed μ y * C ∂μ) = C := by
    rw [integral_mul_const,b.integral_normed,one_mul]
  refine le_trans ?_ hh.le
  refine norm_integral_le_of_norm_le (b.integrable_normed.mul_const C) ?_
  filter_upwards with y
  change ‖b.normed μ y • f (x-y)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (b.nonneg_normed y)]
  exact mul_le_mul_of_nonneg_left (hf _) (b.nonneg_normed y)

def distance (L : ℝ≥0) (b : ContDiffBump (0 : E)) := ((L:ℝ)+1) * b.rOut

def lowered (L : ℝ≥0) (b : ContDiffBump (0 : E)) (φ : E → ℝ) (x : E) :=
  max (φ x - 2*distance L b) 0

def safe (μ : Measure E) (L : ℝ≥0) (b : ContDiffBump (0 : E)) (φ : E → ℝ) :=
  average μ b (lowered L b φ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma positive (L : ℝ≥0) (b : ContDiffBump (0 : E)) : 0 < distance L b :=
  mul_pos (by positivity) b.rOut_pos

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma lowered_lip (b : ContDiffBump (0 : E)) (hf : LipschitzWith L φ) :
    LipschitzWith L (lowered L b φ) := by
  have hh : LipschitzWith L (fun x => φ x - 2*distance L b) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_right]
    exact hf.dist_le_mul x y
  exact hh.max_const 0

lemma safe_bound (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    (L : ℝ≥0) (hb : ∀ x, |φ x| ≤ C) (x : E) : |safe μ L b φ x| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine norm_bound μ b (f := lowered L b φ) (fun y => ?_) x
  rw [Real.norm_eq_abs,lowered,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ (mul_nonneg (by norm_num) (positive L b).le)).trans
    ((le_abs_self _).trans (hb y))) ((abs_nonneg _).trans (hb y))

lemma safe_grad (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    (hf : LipschitzWith L φ) (x : E) :
    ‖fderiv ℝ (safe μ L b φ) x‖ ≤ L := by
  rw [safe,grad_average μ b (lowered_lip b hf)]
  exact norm_bound μ b (fun _ => norm_fderiv_le_of_lipschitz ℝ (lowered_lip b hf)) x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma near (b : ContDiffBump (0 : E)) (hf : LipschitzWith L φ) {x y : E}
    (hy : y ∈ ball x b.rOut) : |φ y - φ x| ≤ distance L b := by
  rw [← Real.dist_eq]
  exact (hf.dist_le_mul _ _).trans
    (mul_le_mul (by linarith) (mem_ball.mp hy).le dist_nonneg (by positivity))

lemma low (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    (hf : LipschitzWith L φ) {x : E} (hx : φ x ≤ distance L b) :
    safe μ L b φ x = 0 := by
  have hh (y : E) (hy : y ∈ ball x b.rOut) : lowered L b φ y = 0 := by
    refine max_eq_right ?_
    linarith only [hx,(abs_le.mp (near b hf hy)).2]
  have hz := hh x (mem_ball_self b.rOut_pos)
  exact (ContDiffBump.normed_convolution_eq_right (φ := b) (μ := μ) (g := lowered L b φ)
    (fun y hy => (hh y hy).trans hz.symm)).trans hz

lemma high (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    (hf : LipschitzWith L φ) {x : E} (hx : 3*distance L b < φ x) :
    safe μ L b φ x = average μ b φ x - 2*distance L b := by
  have hc : (∫ y, b.normed μ y • (2*distance L b) ∂μ) = 2*distance L b := by
    rw [integral_smul_const,b.integral_normed,one_smul]
  refine Eq.trans ?_ (congrArg (fun z => average μ b φ x - z) hc)
  change _ = (∫ y, b.normed μ y • φ (x-y) ∂μ) - _
  rw [← integral_sub (integrable μ b hf.continuous x) (b.integrable_normed.smul_const _)]
  apply integral_congr_ae
  filter_upwards with y
  change b.normed μ y • lowered L b φ (x-y) = _
  rw [← smul_sub]
  by_cases hy : b.normed μ y = 0
  · rw [hy,zero_smul,zero_smul]
  have hs : y ∈ Function.support (b.normed μ) := hy
  rw [b.support_normed_eq,mem_ball,dist_zero_right] at hs
  have hh : x-y ∈ ball x b.rOut := by simpa [mem_ball,dist_eq_norm_sub'] using hs
  rw [lowered,max_eq_left (by linarith only [hx,(abs_le.mp (near b hf hh)).1])]

end FlatContainers.Sob.Mollify
