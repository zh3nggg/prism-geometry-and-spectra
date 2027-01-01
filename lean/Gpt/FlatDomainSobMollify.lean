import Gpt.FlatDomainSobScheme
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
Mollification of a Lipschitz scalar on a finite-dimensional real
space with Haar measure. Differentiate under the integral using the
Lipschitz bound and Rademacher's theorem. The gradients then converge
at almost every point by differentiation of integrals.
-/
noncomputable section
namespace FlatContainers.Sob.Mollify
open MeasureTheory Set Filter ContinuousLinearMap Metric
open scoped ENNReal NNReal ContDiff Topology Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {L : ℝ≥0}

def average (μ : Measure E) (b : ContDiffBump (0 : E)) (φ : E → ℝ) :=
  b.normed μ ⋆[lsmul ℝ ℝ, μ] φ

lemma compact (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E)) :
    HasCompactSupport (b.normed μ) := by
  change IsCompact (tsupport (b.normed μ))
  rw [b.tsupport_normed_eq]
  exact isCompact_closedBall _ _

lemma smooth (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    (hf : Continuous φ) : ContDiff ℝ ∞ (average μ b φ) :=
  (compact μ b).contDiff_convolution_left (lsmul ℝ ℝ) b.contDiff_normed hf.locallyIntegrable

lemma integrable (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    (hf : Continuous φ) (x : E) :
    Integrable (fun y => b.normed μ y • φ (x-y)) μ :=
  (b.continuous_normed.smul (hf.comp (continuous_const.sub continuous_id'))).integrable_of_hasCompactSupport
    (compact μ b).smul_right

lemma differentiable (μ : Measure E) [μ.IsAddHaarMeasure] (hf : LipschitzWith L φ) (x : E) :
    ∀ᵐ y ∂μ, DifferentiableAt ℝ φ (x-y) := by
  have hh : ∀ᵐ z ∂μ.map (fun y => x-y), DifferentiableAt ℝ φ z := by
    rw [(μ.measurePreserving_sub_left x).map_eq]
    exact hf.ae_differentiableAt
  exact ae_of_ae_map (continuous_const.sub continuous_id').aemeasurable hh

lemma grad_average (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    (hf : LipschitzWith L φ) (x : E) :
    fderiv ℝ (average μ b φ) x =
      (b.normed μ ⋆[lsmul ℝ ℝ, μ] (fderiv ℝ φ)) x := by
  let A (x y : E) := b.normed μ y • φ (x-y)
  let B (y : E) := b.normed μ y • fderiv ℝ φ (x-y)
  let c (y : E) := b.normed μ y * (L:ℝ)
  have hc : Integrable c μ := b.integrable_normed.mul_const _
  have hm (x : E) (_ : x ∈ (univ : Set E)) : AEStronglyMeasurable (A x) μ :=
    (integrable μ b hf.continuous x).aestronglyMeasurable
  have hg : AEStronglyMeasurable B μ :=
    b.continuous_normed.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ φ).comp (continuous_const.sub continuous_id').measurable).aestronglyMeasurable
  have hb : ∀ᵐ y ∂μ, ∀ z ∈ (univ : Set E), ‖A z y - A x y‖ ≤ c y * ‖z-x‖ := by
    filter_upwards with y z _
    rw [show A z y - A x y = b.normed μ y • (φ (z-y) - φ (x-y)) from (smul_sub _ _ _).symm,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (b.nonneg_normed y)]
    have hh := hf.norm_sub_le (z-y) (x-y)
    rw [sub_sub_sub_cancel_right] at hh
    exact (mul_le_mul_of_nonneg_left hh (b.nonneg_normed y)).trans_eq (mul_assoc _ _ _).symm
  have hd : ∀ᵐ y ∂μ, HasFDerivAt (fun z => A z y) (B y) x := by
    filter_upwards [differentiable μ hf x] with y hy
    exact (hy.hasFDerivAt.comp x (hasFDerivAt_sub_const y)).const_smul (b.normed μ y)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip' (F := A) univ_mem hm
    (integrable μ b hf.continuous x) hg hb hc hd).2.fderiv

lemma gradient_limit {b : ℕ → ContDiffBump (0 : E)}
    (hb : Tendsto (fun m => (b m).rOut) atTop (𝓝 0))
    (hc : ∀ m, (b m).rOut ≤ 2*(b m).rIn) (hf : LipschitzWith L φ) :
    ∀ᵐ x ∂μ, Tendsto (fun m => fderiv ℝ (average μ (b m) φ) x) atTop (𝓝 (fderiv ℝ φ x)) := by
  have h : MemLp (fderiv ℝ φ) ⊤ μ :=
    memLp_top_of_bound (measurable_fderiv ℝ φ).aestronglyMeasurable L
      (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hf)
  simp_rw [grad_average μ _ hf]
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hb
    (Eventually.of_forall hc) (h.locallyIntegrable le_top)

end FlatContainers.Sob.Mollify
