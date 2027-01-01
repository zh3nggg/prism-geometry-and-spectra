import Gpt.FlatDomainSobMollBound
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Every bounded nonnegative Lipschitz scalar supplies the required smooth
scheme. The support may be restricted all the way to its positivity set.
-/
noncomputable section
namespace FlatContainers.Sob.Mollify
open MeasureTheory Set Filter ContinuousLinearMap Metric
open scoped ENNReal NNReal ContDiff Topology Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {L : ℝ≥0} {C : ℝ} {U V : Set E} {d : ℕ}

def balls (E : Type*) [NormedAddCommGroup E] (m : ℕ) : ContDiffBump (0 : E) :=
  ⟨(1 / ((m:ℝ)+1))/2,1 / ((m:ℝ)+1),by positivity,by
    exact half_lt_self (by positivity)⟩

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma radii (E : Type*) [NormedAddCommGroup E] :
    Tendsto (fun n => (balls E n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma radii_ratio (E : Type*) [NormedAddCommGroup E] (m : ℕ) :
    (balls E m).rOut ≤ 2*(balls E m).rIn := by
  simp only [balls]
  linarith

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma shrink (E : Type*) [NormedAddCommGroup E] (L : ℝ≥0) (c : ℝ) :
    Tendsto (fun n => c * distance L (balls E n)) atTop (𝓝 0) := by
  simpa only [distance,mul_zero] using (((radii E).const_mul ((L:ℝ)+1)).const_mul c)

lemma support (μ : Measure E) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : E))
    (hf : LipschitzWith L φ) : tsupport (safe μ L b φ) ⊆ {x | 0 < φ x} := by
  have hh : Function.support (safe μ L b φ) ⊆ {x | distance L b ≤ φ x} := by
    intro x hx
    exact le_of_not_gt fun h => hx (low μ b hf h.le)
  exact (closure_minimal hh (isClosed_le continuous_const hf.continuous)).trans
    fun _ hx => lt_of_lt_of_le (positive L b) hx

lemma value (μ : Measure E) [μ.IsAddHaarMeasure] (hf : LipschitzWith L φ)
    (hp : ∀ x, 0 ≤ φ x) (x : E) :
    Tendsto (fun m => safe μ L (balls E m) φ x) atTop (𝓝 (φ x)) := by
  rcases (hp x).eq_or_lt with h|h
  · have hh (m : ℕ) : safe μ L (balls E m) φ x = φ x :=
      (low μ _ hf (h ▸ (positive L _).le)).trans h
    exact tendsto_const_nhds.congr (fun m => (hh m).symm)
  · have hl : Tendsto (fun m => average μ (balls E m) φ x) atTop (𝓝 (φ x)) :=
      ContDiffBump.convolution_tendsto_right_of_continuous (radii E) hf.continuous x
    have hc := hl.sub (shrink E L 2)
    rw [sub_zero] at hc
    refine hc.congr' ?_
    filter_upwards [(shrink E L 3).eventually (gt_mem_nhds h)] with m hm
    exact (high μ _ hf hm).symm

lemma grad_low (μ : Measure E) [μ.IsAddHaarMeasure] (hf : LipschitzWith L φ)
    {x : E} (hx : φ x = 0) (b : ContDiffBump (0 : E)) :
    fderiv ℝ (safe μ L b φ) x = 0 := by
  have he : safe μ L b φ =ᶠ[𝓝 x] fun _ => 0 := by
    have hh : φ x < distance L b := hx ▸ positive L b
    filter_upwards [hf.continuous.continuousAt.eventually (gt_mem_nhds hh)] with y hy
    exact low μ b hf hy.le
  rw [he.fderiv_eq,fderiv_const_apply]

lemma grad_high (μ : Measure E) [μ.IsAddHaarMeasure] (hf : LipschitzWith L φ)
    {x : E} (b : ContDiffBump (0 : E)) (hx : 3*distance L b < φ x) :
    fderiv ℝ (safe μ L b φ) x = fderiv ℝ (average μ b φ) x := by
  have he : safe μ L b φ =ᶠ[𝓝 x] fun z => average μ b φ z - 2*distance L b := by
    filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact high μ b hf hy
  rw [he.fderiv_eq,fderiv_sub_const]

lemma derivative (hf : LipschitzWith L φ) (hp : ∀ x, 0 ≤ φ x) :
    ∀ᵐ x ∂μ, Tendsto (fun m => fderiv ℝ (safe μ L (balls E m) φ) x)
      atTop (𝓝 (fderiv ℝ φ x)) := by
  filter_upwards [gradient_limit (μ := μ) (radii E) (radii_ratio E) hf] with x hx
  rcases (hp x).eq_or_lt with h|h
  · have hm : IsLocalMin φ x := Eventually.of_forall fun y => h.symm.le.trans (hp y)
    rw [hm.fderiv_eq_zero]
    exact tendsto_const_nhds.congr fun m => (grad_low μ hf h.symm (balls E m)).symm
  · refine hx.congr' ?_
    filter_upwards [(shrink E L 3).eventually (gt_mem_nhds h)] with m hm
    exact (grad_high μ hf _ hm).symm

theorem exists_scheme (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E)
    (hf : LipschitzWith L φ) (hp : ∀ x, 0 ≤ φ x) (hb : ∀ x, |φ x| ≤ C)
    (hv : U ∩ {x | 0 < φ x} ⊆ V) :
    Nonempty (Scheme μ e U V φ (fun i => D (e i) φ)) := by
  obtain ⟨M,hM⟩ := (Set.finite_range e).isBounded.exists_norm_le
  let B := max (max C 0) ((L:ℝ)*M)
  refine ⟨⟨fun m => safe μ L (balls E m) φ,B,(le_max_right C _).trans (le_max_left _ _),
    fun m => smooth μ _ (lowered_lip _ hf).continuous,
    fun m => (inter_subset_inter_right U (support μ _ hf)).trans hv,
    fun m x => (safe_bound μ _ L hb x).trans ((le_max_left C _).trans (le_max_left _ _)),
    ?_,Eventually.of_forall (value μ hf hp),?_⟩⟩
  · intro m i x
    rw [D,← Real.norm_eq_abs]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (safe_grad μ _ hf x) (hM _ (mem_range_self i)) (norm_nonneg _)
        L.coe_nonneg)).trans (le_max_right _ _)
  · intro i
    filter_upwards [derivative (μ := μ) hf hp] with x hx
    have hc : Continuous (fun T : E →L[ℝ] ℝ => T (e i)) :=
      continuous_id'.clm_apply continuous_const
    exact (hc.tendsto _).comp hx

end FlatContainers.Sob.Mollify
#print axioms FlatContainers.Sob.Mollify.exists_scheme
