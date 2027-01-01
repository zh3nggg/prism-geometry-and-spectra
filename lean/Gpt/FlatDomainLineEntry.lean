import Gpt.FlatDomainLineFamily
import Gpt.FlatDomainSobMult
import Gpt.FlatDomainSobChart
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Gpt.FlatDomainFKFirst

/-!
Localized weighted vertical estimate. The multiplier m is any bounded
real function of the reciprocal chart. On each slice it is constant.
The resulting norm inequality passes through the gradient graph
closure by continuity of multiplication on L².
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder
open MeasureTheory Set Filter Metric Sob Dirichlet
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {U : Region} {a : Bool} {P x y : ℝ} {w : Point → ℂ}

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def average (a : Bool) (F : Point → ℝ) (x : ℝ) := ∫ y, F (insert a x y)

lemma compare {F H : Point → ℝ} (hf : Integrable F) (hh : Integrable H)
    (h : ∀ᵐ x ∂volume, average a F x ≤ average a H x) :
    (∫ z, F z) ≤ ∫ z, H z := by
  have hf' : Integrable F ((volume : Measure ℝ).prod volume) := hf
  have hh' : Integrable H ((volume : Measure ℝ).prod volume) := hh
  change (∫ z, F z ∂(volume : Measure ℝ).prod volume) ≤
    ∫ z, H z ∂(volume : Measure ℝ).prod volume
  cases a
  · rw [integral_prod _ hf',integral_prod _ hh']
    exact integral_mono_ae hf'.integral_prod_left hh'.integral_prod_left h
  · rw [integral_prod_symm _ hf',integral_prod_symm _ hh']
    exact integral_mono_ae hf'.integral_prod_right hh'.integral_prod_right h

lemma dominated_slice (hu : IsOpen U) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ U) (hx : width U a x ≠ ⊤)
    {r : ℝ} (hr : (width U a x).toReal ≤ r) :
    (Real.pi / r)^2 * (∫ y, ‖w (insert a x y)‖^2) ≤
      ∫ y, ‖D (axes (index a)) w (insert a x y)‖^2 := by
  by_cases hn : (fibre U a x).Nonempty
  · have hl : 0 < (width U a x).toReal := ENNReal.toReal_pos
      ((fibre_open hu a x).measure_pos volume hn).ne' hx
    have hh := div_le_div_of_nonneg_left Real.pi_pos.le hl hr
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (div_nonneg Real.pi_pos.le (hl.le.trans hr)) hh 2)
      (integral_nonneg (fun _ => sq_nonneg _))).trans (slice_bound hu hw hc hs hx)
  · have he (y : ℝ) : w (insert a x y) = 0 := by
      exact image_eq_zero_of_notMem_tsupport fun h => hn ⟨y,hs h⟩
    simp only [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,mul_zero]
    exact integral_nonneg (fun _ => sq_nonneg _)

lemma multiply {u : H} {C : ℝ} {m : Point → ℝ} (b : Bound volume C m)
    (h : ⇑u =ᵐ[volume] w) :
    Integrable (fun z => m z ^ 2 * ‖w z‖ ^ 2) ∧
    ‖b.mul ℂ u‖^2 = ∫ z, m z ^ 2 * ‖w z‖ ^ 2 := by
  have he : (fun z => ‖b.mul ℂ u z‖^2) =ᵐ[volume] fun z => m z ^ 2 * ‖w z‖ ^ 2 := by
    filter_upwards [b.act u,h] with z hz hh
    rw [hz,hh,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (b.mul ℂ u))).mp (Lp.memLp _)
  exact ⟨hi.congr he,(wave_norm _).trans (integral_congr_ae he)⟩

namespace Width
variable {hp : 0 < P} (d : Width U a hp) {m : ℝ → ℝ} {C D : ℝ}

def cost (s : ℝ) := Real.pi / d.u s

lemma on_slice (hu : IsOpen U) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ U) (hx : width U a x ≠ ⊤)
    (h : (width U a x).toReal ≤ d.g (phase hp x)) (m : ℝ → ℝ) :
    average a (fun z => (m (d.chart z) * d.cost (d.chart z))^2 * ‖w z‖^2) x ≤
      average a (fun z => (m (d.chart z))^2 * ‖Sob.D (axes (index a)) w z‖^2) x := by
  have he (y : ℝ) : d.chart (insert a x y) = d.clock (phase hp x) := by
    simp [chart]
  simp only [average,he,cost,d.u_clock (phase_range hp x),integral_const_mul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dominated_slice hu hw hc hs hx h) (sq_nonneg _)

theorem weighted_test (hu : Body U) (b : Bound volume C (m ∘ d.chart))
    (c : Bound volume D ((fun s => m s * d.cost s) ∘ d.chart))
    {p : Pair ℂ (volume : Measure Point) 2} (h : p ∈ test ℂ volume axes U) :
    ‖c.mul ℂ p.1‖^2 ≤ ‖b.mul ℂ (p.2 (index a))‖^2 := by
  obtain ⟨w,hw,hc,hs,h1,h2⟩ := h
  obtain ⟨hi,he⟩ := multiply c h1
  obtain ⟨hj,hj'⟩ := multiply b (h2 (index a))
  rw [he,hj']
  apply compare (a := a) hi hj
  filter_upwards [width_finite hu a,d.dominates] with x hx hd
  exact d.on_slice hu.opens hw hc hs hx hd m

theorem weighted (hu : Body U) (b : Bound volume C (m ∘ d.chart))
    (c : Bound volume D ((fun s => m s * d.cost s) ∘ d.chart)) (v : Domain U) :
    ‖c.mul ℂ v.val‖^2 ≤ ‖b.mul ℂ (G U v (index a))‖^2 := by
  let S : Set (Pair ℂ (volume : Measure Point) 2) :=
    {p | ‖c.mul ℂ p.1‖^2 ≤ ‖b.mul ℂ (p.2 (index a))‖^2}
  have hl : Continuous (fun p : Pair ℂ (volume : Measure Point) 2 => c.mul ℂ p.1) :=
    (c.mul ℂ).continuous.comp continuous_fst
  have hr : Continuous (fun p : Pair ℂ (volume : Measure Point) 2 =>
      b.mul ℂ (p.2 (index a))) :=
    (b.mul ℂ).continuous.comp ((PiLp.continuous_apply 2 _ (index a)).comp continuous_snd)
  have hc : IsClosed S := isClosed_le (hl.norm.pow 2) (hr.norm.pow 2)
  have ht : (test ℂ volume axes U : Set (Pair ℂ (volume : Measure Point) 2)) ⊆ S :=
    fun _ h => d.weighted_test hu b c h
  have he : (v.val,G U v) ∈ closure (test ℂ volume axes U :
      Set (Pair ℂ (volume : Measure Point) 2)) := grad_mem v
  change (v.val,G U v) ∈ S
  exact closure_minimal ht hc he

end Width
end FlatContainers.Plane.Cylinder
#print axioms FlatContainers.Plane.Cylinder.Width.weighted
end


/-!
Localized mass and gradient densities are obtained from the
Radon–Nikodym theorem. The weighted estimate applied to every
measurable event gives the transverse inequality almost everywhere.
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder
open MeasureTheory Set Filter Metric Sob Dirichlet
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {U : Region} {a : Bool} {P x y : ℝ} {w : Point → ℂ}

open Sections
namespace Width
variable {hp : 0 < P} (d : Width U a hp)

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

lemma slice_exists (hu : UnitArea U) (v : H) :
    ∃ n : ℝ → ℝ, Slice (d.family hu) d.chart v n ∧ Integrable n (d.family hu).base := by
  let μ := (d.family hu).base
  let F (z : Point) := ENNReal.ofReal (‖v z‖^2)
  let ν := (volume.withDensity F).map d.chart
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have : IsFiniteMeasure (volume.withDensity F) :=
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hv : ν ≪ μ := by
    apply Measure.AbsolutelyContinuous.mk
    intro A ha hh
    have hh' := d.nonsingular hu hh
    rw [Measure.map_apply d.chart_meas ha] at hh'
    unfold ν
    rw [Measure.map_apply d.chart_meas ha]
    exact withDensity_absolutelyContinuous _ _ hh'
  let n (s : ℝ) := (ν.rnDeriv μ s).toReal
  have hm : Measurable n := (Measure.measurable_rnDeriv ν μ).ennreal_toReal
  have hp (s : ℝ) : 0 ≤ n s := ENNReal.toReal_nonneg
  have he : (fun s => ENNReal.ofReal (n s)) =ᵐ[μ] ν.rnDeriv μ :=
    (Measure.rnDeriv_lt_top ν μ).mono fun _ h => ENNReal.ofReal_toReal h.ne
  refine ⟨n,⟨d.chart_meas,hm,hp,?_⟩,hm.aestronglyMeasurable,?_⟩
  · exact (Measure.withDensity_rnDeriv_eq ν μ hv).symm.trans
      (withDensity_congr_ae he.symm)
  · apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr
    rw [lintegral_congr_ae he]
    exact Measure.lintegral_rnDeriv_lt_top ν μ

lemma cost_meas : Measurable d.cost := measurable_const.div d.u_meas

lemma cost_bound (s : ℝ) : |d.cost s| ≤ Real.pi / d.c := by
  rw [cost,abs_of_pos (div_pos Real.pi_pos (d.u_pos s))]
  exact div_le_div_of_nonneg_left Real.pi_pos.le d.pos (d.lower _)

lemma charged {hu : UnitArea U} {n : ℝ → ℝ} (hn : Integrable n (d.family hu).base) :
    Integrable (fun s => n s * d.cost s ^ 2) (d.family hu).base := by
  refine (hn.norm.mul_const ((Real.pi / d.c)^2)).mono'
    (hn.aestronglyMeasurable.mul (d.cost_meas.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with s
  rw [norm_mul,norm_pow,Real.norm_eq_abs (d.cost s)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (d.cost_bound s) _) (norm_nonneg _)

lemma restricted_power {hu : UnitArea U} {m n : ℝ → ℝ} {C : ℝ} {v : H} {A : Set ℝ}
    (h : Slice (d.family hu) d.chart v n) (ha : MeasurableSet A)
    (hm : Measurable m) (b : Bound volume C ((A.indicator m) ∘ d.chart)) :
    ‖b.mul ℂ v‖^2 = ∫ s in A, n s * m s^2 ∂(d.family hu).base := by
  rw [h.power (hm.indicator ha) b,← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ A <;> simp [hs]

lemma local_price (hu : UnitArea U) (v : Domain U)
    {n q : ℝ → ℝ} (hn : Slice (d.family hu) d.chart v.val n)
    (hq : Slice (d.family hu) d.chart (G U v (index a)) q)
    {A : Set ℝ} (ha : MeasurableSet A) :
    (∫ s in A, n s * d.cost s^2 ∂(d.family hu).base) ≤ ∫ s in A, q s ∂(d.family hu).base := by
  let m := A.indicator (fun _ => (1:ℝ))
  have b : Bound volume 1 (m ∘ d.chart) := by
    refine ⟨((measurable_const.indicator ha).comp d.chart_meas).aestronglyMeasurable,?_⟩
    filter_upwards with z
    by_cases hz : d.chart z ∈ A <;> simp [m,hz]
  have c : Bound volume (Real.pi / d.c) ((A.indicator d.cost) ∘ d.chart) := by
    refine ⟨((d.cost_meas.indicator ha).comp d.chart_meas).aestronglyMeasurable,?_⟩
    filter_upwards with z
    by_cases hz : d.chart z ∈ A
    · simpa only [Function.comp_apply,indicator_of_mem hz] using d.cost_bound (d.chart z)
    · simp only [Function.comp_apply,indicator_of_notMem hz,abs_zero]
      exact div_nonneg Real.pi_pos.le d.pos.le
  have he : A.indicator d.cost = fun s => m s * d.cost s := by
    funext s
    by_cases hs : s ∈ A <;> simp [m,hs]
  have hl := d.restricted_power hn ha d.cost_meas c
  have hr := d.restricted_power hq ha measurable_const b
  simp only [one_pow,mul_one] at hr
  rw [← hl,← hr]
  clear hl
  revert c
  rw [he]
  intro c
  exact d.weighted hu.toBody b c v

theorem vertical (hu : UnitArea U) (v : Domain U)
    {n q : ℝ → ℝ} (hn : Slice (d.family hu) d.chart v.val n)
    (hq : Slice (d.family hu) d.chart (G U v (index a)) q)
    (hi : Integrable n (d.family hu).base) (hj : Integrable q (d.family hu).base) :
    ∀ᵐ s ∂(d.family hu).base, Real.pi^2*n s ≤ (d.u s)^2*q s := by
  have he := ae_le_of_forall_setIntegral_le (d.charged hi) hj
    (fun _ ha _ => d.local_price hu v hn hq ha)
  filter_upwards [he] with s hs
  change n s * (Real.pi / d.u s)^2 ≤ q s at hs
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (d.u_pos s))] at hs
  rwa [mul_comm,mul_comm _ (q s)]

theorem trace_exists (hu : UnitArea U) (v : Domain U) :
    Nonempty (Trace (d.family hu) d.chart v.val (G U v)) := by
  choose q hq hj using fun i : Fin 2 => d.slice_exists hu (G U v i)
  obtain ⟨n,hn,hi⟩ := d.slice_exists hu v.val
  constructor
  refine ⟨n,fun s => q 0 s + q 1 s,⟨hn.meas,hn.pos,hi,(hj 0).add (hj 1),
    Eventually.of_forall fun s => add_nonneg ((hq 0).pos s) ((hq 1).pos s),?_⟩,hn,?_⟩
  · filter_upwards [d.vertical hu v hn (hq (index a)) hi (hj _)] with s hs
    left
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [← Fin.sum_univ_two (fun i => q i s)]
    exact Finset.single_le_sum (f := fun i => q i s) (fun i _ => (hq i).pos s) (Finset.mem_univ _)
  · intro A ha
    rw [integral_add (hj 0).integrableOn (hj 1).integrableOn,Fin.sum_univ_two,
      (hq 0).localMass ha,(hq 1).localMass ha]

def trace (hu : UnitArea U) (v : Domain U) : Along (d.fold hu) v :=
  Classical.choice (d.trace_exists hu v)

end Width
end FlatContainers.Plane.Cylinder
#print axioms FlatContainers.Plane.Cylinder.Width.slice_exists
#print axioms FlatContainers.Plane.Cylinder.Width.vertical
#print axioms FlatContainers.Plane.Cylinder.Width.trace
end


/-!
Physical planar replacement in every energy window. The hypotheses
on the nonempty open set only require finite area. The spectral
levels are the min-max levels of the closed complex Dirichlet graph.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {U : Region} {j : ℕ}

theorem charts : Charts := by
  intro V hv a P hp
  by_cases h : Gap V a P
  · exact Or.inl h
  obtain ⟨d⟩ := Cylinder.exists_width hv.toBody hp h
  exact Or.inr ⟨d.fold hv,⟨⟨d.reciprocal hv,d.trace hv⟩⟩⟩

theorem window (hu : Body U) (hj : 1 ≤ j) {E : ℝ} (he : area U * eigen U j ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  geometric_window charts hu hj he

theorem low (hu : Body U) (hj : 1 ≤ j) (he : area U * eigen U j ≤ 75*(j:ℝ)) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*j/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i := by
  have hh : 375*area U*j/8 = 5*area U*(75*(j:ℝ))/8 := by ring
  rw [hh]
  exact window hu hj he

theorem after_window
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (eigen U)))
    (sine : (canonical compactness first).Sine H K) (hu : Body U) (hj : 1 ≤ j) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*j/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  geometric_all charts hc sine hu hj

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.charts
#print axioms FlatContainers.Plane.Dirichlet.window
#print axioms FlatContainers.Plane.Dirichlet.low
#print axioms FlatContainers.Plane.Dirichlet.after_window
end
