import Gpt.ShapeGapTranslate

/-! Estimates of the ball smoothing operator on the smooth test graph. -/

noncomputable section
namespace Prism.ShapeGap.Compactness
open Set Filter MeasureTheory Metric FlatContainers
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure E} [μ.IsAddHaarMeasure] {d : ℕ}

variable {b : Module.Basis (Fin d) ℝ E} {U : Set E} {K r : ℝ}

def window (μ : Measure E) (r : ℝ) := μ.real (ball 0 r)

omit [BorelSpace E] in
lemma window_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    0 < window μ r := ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_ne_top

lemma finite_ball {Y : Type*} [NormedAddCommGroup Y] {f : E → Y} (hf : Continuous f) :
    IntegrableOn f (ball 0 r) μ :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) r)).mono_set
    ball_subset_closedBall

lemma integral_ball_sq {f : E → 𝕜} (hf : Continuous f) (hr : 0 < r) :
    ‖∫ y in ball 0 r, f y ∂μ‖^2 ≤
      window μ r * ∫ y in ball 0 r, ‖f y‖^2 ∂μ := by
  let : IsFiniteMeasure (μ.restrict (ball 0 r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have he : (μ.restrict (ball 0 r)).real univ = window μ r := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    rfl
  rw [← he]
  exact sq_average (finite_ball hf) (finite_ball (hf.norm.pow 2)) (by rw [he]; exact window_pos μ hr)

lemma local_sq {f : E → 𝕜} (hf : Continuous f) (hr : 0 < r)
    (hi : Integrable (fun y => ‖f y‖^2) μ) :
    ‖∫ y in ball 0 r, f y ∂μ‖^2 ≤ window μ r * ∫ y, ‖f y‖^2 ∂μ :=
  (integral_ball_sq hf hr).trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _))
    (window_pos μ hr).le)

namespace Witness
variable {u v : Sob.Pair 𝕜 μ d} (a : Witness μ b U u)

def blur (r : ℝ) (x : E) := ∫ y in ball 0 r, a.f (x+y) ∂μ

omit [FiniteDimensional ℝ E] in
lemma left (x : E) : MemLp (fun y => a.f (x+y)) 2 μ :=
  ((Lp.memLp _).ae_eq a.wave).comp_measurePreserving (measurePreserving_add_left μ x)

lemma blur_sub (c : Witness μ b U v) (r : ℝ) (x : E) :
    (a.sub c).blur r x = a.blur r x-c.blur r x := by
  exact integral_sub (finite_ball (a.smooth.continuous.comp
    (continuous_const.add continuous_id))) (finite_ball (c.smooth.continuous.comp
    (continuous_const.add continuous_id)))

lemma blur_bound {L : ℝ} (hu : ‖u.1‖ ≤ L) (hr : 0 < r) (x : E) :
    ‖a.blur r x‖ ≤ Real.sqrt (window μ r * L^2) := by
  apply Real.le_sqrt_of_sq_le
  have hf : Continuous (fun y => a.f (x+y)) :=
    a.smooth.continuous.comp (continuous_const.add continuous_id)
  refine (local_sq hf hr ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp
    (a.left x))).trans ?_
  have he : (∫ y, ‖a.f (x+y)‖^2 ∂μ) = ‖u.1‖^2 :=
    (integral_add_left_eq_self (fun y => ‖a.f y‖^2) x).trans a.mass
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (window_pos μ hr).le

lemma blur_lip {L : ℝ} (hK : Controls b 𝕜 K) (hu : ‖u.2‖ ≤ L) (hr : 0 < r) (x z : E) :
    dist (a.blur r x) (a.blur r z) ≤ Real.sqrt (window μ r*K^2*L^2)*dist x z := by
  let f (y : E) := a.f (x+y)-a.f (z+y)
  have hc (p : E) : Continuous (fun y => a.f (p+y)) :=
    a.smooth.continuous.comp (continuous_const.add continuous_id)
  have hf : Continuous f := (hc x).sub (hc z)
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp
    ((a.left x).sub (a.left z))
  have he : (∫ y, ‖f y‖^2 ∂μ) = ∫ y, ‖a.f (y+(x-z))-a.f y‖^2 ∂μ := by
    refine Eq.trans ?_ (integral_add_left_eq_self (fun y => ‖a.f (y+(x-z))-a.f y‖^2) z)
    apply integral_congr_ae
    filter_upwards with y
    rw [show z+y+(x-z) = x+y by abel]
  rw [dist_eq_norm,blur,blur,← integral_sub (finite_ball (hc x)) (finite_ball (hc z))]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  refine (local_sq hf hr hi).trans ?_
  rw [he]
  have hw := window_pos μ hr
  refine (mul_le_mul_of_nonneg_left ((a.shift hK (x-z)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (sq_nonneg _))) hw.le).trans_eq ?_
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),dist_eq_norm]
  ring

lemma blur_meas (hK : Controls b 𝕜 K) (hr : 0 < r) : Measurable (a.blur r) := by
  let L : NNReal := ⟨_,Real.sqrt_nonneg (window μ r*K^2*‖u.2‖^2)⟩
  have he : LipschitzWith L (a.blur r) := LipschitzWith.of_dist_le_mul
    (a.blur_lip hK le_rfl hr)
  exact he.continuous.measurable

end Witness

#print axioms Witness.blur_lip

end Prism.ShapeGap.Compactness
end


/-!
Comparison with smoothed waves on a set of finite measure. The error
estimate depends only on the gradient, the basis, and the chosen scale.
-/

noncomputable section
namespace Prism.ShapeGap.Compactness
open Set Filter MeasureTheory Metric FlatContainers
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure E} [μ.IsAddHaarMeasure] {d : ℕ}

variable {b : Module.Basis (Fin d) ℝ E} {U : Set E} {K r : ℝ}

namespace Witness
variable {u : Sob.Pair 𝕜 μ d} (a : Witness μ b U u)

def osc (z : E × E) := ‖a.f (z.1+z.2)-a.f z.1‖^2

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma osc_cts : Continuous a.osc := by
  have hc := a.smooth.continuous
  exact ((hc.comp (continuous_fst.add continuous_snd)).sub (hc.comp continuous_fst)).norm.pow _

omit [FiniteDimensional ℝ E] in
lemma osc_int (y : E) : Integrable (fun x => a.osc (x,y)) μ := by
  have hm := (Lp.memLp _).ae_eq a.wave
  have h := (hm.comp_measurePreserving (measurePreserving_add_right μ y)).sub hm
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

lemma interior (hK : Controls b 𝕜 K) (_hr : 0 < r) :
    Integrable (fun x => ∫ y in ball 0 r, a.osc (x,y) ∂μ) μ ∧
    (∫ x, ∫ y in ball 0 r, a.osc (x,y) ∂μ ∂μ) ≤
      window μ r*((K*r)^2*‖u.2‖^2) := by
  let ν := μ.restrict (ball 0 r)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let C := (K*r)^2*‖u.2‖^2
  have hf : ∀ᵐ y ∂ν, (∫ x, a.osc (x,y) ∂μ) ≤ C := by
    filter_upwards [ae_restrict_mem (μ := μ) (show MeasurableSet (ball (0 : E) r) from measurableSet_ball)] with y hy
    refine (a.shift hK y).trans ?_
    have he := (mem_ball_zero_iff.mp hy).le
    rw [mul_pow]
    unfold C
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) he _) (sq_nonneg _)) (sq_nonneg _)
  have hi : Integrable a.osc (μ.prod ν) := by
    refine (integrable_prod_iff' a.osc_cts.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall a.osc_int,?_⟩
    refine (integrable_const C).mono' a.osc_cts.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hf] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have he (x : E) : ‖a.osc (x,y)‖ = a.osc (x,y) := by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ a.osc (x,y) from sq_nonneg _)]
    simp_rw [he]
    exact hy
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod a.osc hi,integral_prod_symm a.osc hi]
  refine (integral_mono_ae hi.integral_prod_right (integrable_const C) hf).trans_eq ?_
  unfold ν
  rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
  rfl

lemma pointwise (hr : 0 < r) (x : E) :
    (window μ r)^2*‖a.f x‖^2 ≤
      2*window μ r*(∫ y in ball 0 r, a.osc (x,y) ∂μ) + 2*‖a.blur r x‖^2 := by
  have hc : Continuous (fun y => a.f (x+y)) :=
    a.smooth.continuous.comp (continuous_const.add continuous_id)
  have ht := integral_ball_sq (μ := μ) (hc.sub (continuous_const (y := a.f x))) hr
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (finite_ball hc) (finite_ball continuous_const),setIntegral_const] at ht
  change ‖a.blur r x-window μ r • a.f x‖^2 ≤
    window μ r*(∫ y in ball 0 r, a.osc (x,y) ∂μ) at ht
  have hs := norm_sub_le (a.blur r x) (a.blur r x-window μ r • a.f x)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (window_pos μ hr)] at hs
  have hm := pow_le_pow_left₀ (mul_nonneg (window_pos μ hr).le (norm_nonneg _)) hs 2
  rw [mul_pow] at hm
  nlinarith only [hm,ht,sq_nonneg (‖a.blur r x‖-‖a.blur r x-window μ r • a.f x‖)]

lemma compare (hU : μ U ≠ ⊤) (hK : Controls b 𝕜 K) (hr : 0 < r) :
    ‖u.1‖^2 ≤ 2*(K*r)^2*‖u.2‖^2 +
      (2/(window μ r)^2)*(∫ x in U, ‖a.blur r x‖^2 ∂μ) := by
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hw := window_pos μ hr
  obtain ⟨hi,he⟩ := a.interior hK hr
  have hsup (x) (hx : x ∉ U) : ‖a.f x‖^2 = 0 := by
    have hz : a.f x = 0 := by
      by_contra hn
      exact hx (a.keep (subset_tsupport _ hn))
    simp [hz]
  have hi' : IntegrableOn (fun x => ‖a.blur r x‖^2) U μ := by
    refine (integrable_const (Real.sqrt (window μ r*‖u.1‖^2)^2)).mono'
      ((a.blur_meas hK hr).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (a.blur_bound le_rfl hr x) _
  have h := integral_mono (a.finite.integrableOn.const_mul ((window μ r)^2))
    ((hi.integrableOn.const_mul (2*window μ r)).add (hi'.const_mul 2)) (a.pointwise hr)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (hi.integrableOn.const_mul _) (hi'.const_mul _),
    integral_const_mul,integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero hsup,
    a.mass] at h
  have hc := setIntegral_le_integral (s := U) hi (Eventually.of_forall fun _ =>
    integral_nonneg (fun _ => sq_nonneg _))
  refine le_of_mul_le_mul_left ?_ (pow_pos hw 2)
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (hc.trans he) (mul_pos (by norm_num) hw).le) le_rfl).trans_eq ?_)
  field_simp

end Witness

#print axioms Witness.compare

end Prism.ShapeGap.Compactness

