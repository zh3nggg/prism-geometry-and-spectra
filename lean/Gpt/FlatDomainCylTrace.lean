import Gpt.FlatDomainCylFK
import Gpt.FlatDomainLineEntry

/-!
The base slit omits a null seam. The periodic open set, including
the seam, gives a positive width bound on the full compact horizontal
period whenever every vertical line meets it.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open FlatContainers.Plane.Cylinder Sections Sections.Family Metric
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck

variable {U : Region} {x : ℝ} (c : Deck)

def Across (U : Region) : Prop := ∀ x ∈ Icc 0 c.P, ∃ y : ℝ, (x,y) ∈ U

lemma slit_width (hx : x ∈ Ioo 0 c.P) :
    width (c.slit U 0) false x = width U false x := by
  have he : fibre (c.slit U 0) false x = fibre U false x := by
    ext y
    change ((x,y) ∈ U ∧ x ∈ Ioo 0 (0+c.P)) ↔ (x,y) ∈ U
    simp [hx]
  rw [width,he]
  rfl

lemma uniform (hu : c.Opened U) (ha : c.Across U) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 c.P, ENNReal.ofReal r ≤ width U false t := by
  have hl (x : ℝ) : ∃ r : ℝ, 0 < r ∧
      (x ∈ Icc 0 c.P → ∀ᶠ t in 𝓝 x, ENNReal.ofReal r ≤ width U false t) := by
    by_cases h : x ∈ Icc 0 c.P
    · obtain ⟨y,hy⟩ := ha x h
      obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hu.opens.mem_nhds hy)
      refine ⟨r,hr,fun _ => ?_⟩
      filter_upwards [Metric.ball_mem_nhds x hr] with t ht
      have hh : Ioo y (y+r) ⊆ fibre U false t := by
        intro s hs
        apply hb
        change dist (t,s) (x,y) < r
        rw [Prod.dist_eq]
        exact max_lt ht (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2])
      exact (show ENNReal.ofReal r = volume (Ioo y (y+r)) from by
        rw [Real.volume_Ioo,add_sub_cancel_left]).trans_le (measure_mono hh)
    · exact ⟨1,one_pos,fun hx => (h hx).elim⟩
  choose r hr hh using hl
  let W := fun x => {t | ENNReal.ofReal (r x) ≤ width U false t}
  obtain ⟨s,_,hs⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) c.P)).elim_nhds_subcover W hh
  obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hs (show (0:ℝ) ∈ Icc 0 c.P from ⟨le_rfl,c.pos.le⟩))
  obtain ⟨a,_,ht⟩ := s.exists_min_image r ⟨z,hz⟩
  refine ⟨r a,hr a,fun t h => ?_⟩
  obtain ⟨w,hw,h'⟩ := mem_iUnion₂.mp (hs h)
  exact (ENNReal.ofReal_le_ofReal (ht w hw)).trans h'

abbrev WidthOf (U : Region) := Width (c.slit U 0) false c.pos

theorem width_exists (hu : c.Opened U) (ha : c.Across U) : Nonempty (c.WidthOf U) := by
  obtain ⟨r,hr,hl⟩ := c.uniform hu ha
  let V := c.slit U 0
  let g (t : ℝ) := max r (total V false c.P t).toReal
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 c.P),
      ENNReal.ofReal (g t) = total V false c.P t := by
    filter_upwards [total_finite hu.base false c.pos,ae_restrict_mem measurableSet_Ioc,
      (volume.restrict (Ioc 0 c.P)).ae_ne c.P] with t ht hi hne
    have hh : ENNReal.ofReal r ≤ total V false c.P t := by
      have hw : width V false t ≤ total V false c.P t := by
        have hh := le_tsum (f := fun n : ℤ => width V false (t+(n:ℝ)*c.P)) 0
        rw [Int.cast_zero,zero_mul,add_zero] at hh
        exact hh
      have ht' : t ∈ Ioo 0 c.P := ⟨hi.1,hi.2.lt_of_ne hne⟩
      exact (hl t (Ioc_subset_Icc_self hi)).trans ((c.slit_width ht').symm.trans_le hw)
    have h' := ENNReal.toReal_mono ht hh
    rw [ENNReal.toReal_ofReal hr.le] at h'
    unfold g
    rw [max_eq_right h',ENNReal.ofReal_toReal ht]
  refine ⟨⟨g,measurable_const.max (total_meas hu.base.opens false c.P).ennreal_toReal,r,hr,
    fun _ => le_max_left _ _,?_,?_⟩⟩
  · filter_upwards [phase_ae c.pos (total_finite hu.base false c.pos)] with t ht
    obtain ⟨n,hn⟩ := phase_lift c.pos t
    have hh : width V false t ≤ total V false c.P (phase c.pos t) := by
      have hh := le_tsum (f := fun j : ℤ => width V false (phase c.pos t+(j:ℝ)*c.P)) n
      rw [hn] at hh
      exact hh
    exact (ENNReal.toReal_mono ht hh).trans (le_max_right _ _)
  · ext A hA
    have hm := (phase_meas c.pos).comp (coord_lip false).continuous.measurable
    rw [Measure.map_apply hm hA,Measure.restrict_apply (hA.preimage hm),inter_comm,
      total_cut hu.base.opens false c.pos hA,withDensity_apply _ hA]
    rw [← Measure.restrict_restrict hA]
    exact lintegral_congr_ae (ae_restrict_of_ae (he.mono fun _ h => h.symm))

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.width_exists
end


/-!
Derive the transverse estimate on every measurable family of fibres.
The smooth graph extension is used inside the strip, no trace condition
is imposed along its two vertical sides.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open FlatContainers.Plane.Cylinder Sections Sections.Family Metric
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable {c : Deck} {U : Region} {p q : State}

lemma test_base (hp : p ∈ c.tests U) :
    ∃ q ∈ Sob.test ℂ volume axes U, p = transfer (clip 0 c.P) q := by
  obtain ⟨hl,q,hq,he⟩ := hp
  have hh := transfer_clip.mp hl
  have ht : transfer (c.chart 0) p = p :=
    Prod.ext (c.chart_base hh.1) (PiLp.ext fun i => c.chart_base (hh.2 i))
  refine ⟨q,hq,?_⟩
  rw [← ht]
  change transfer (clip 0 (0+c.P)) (transfer c.tile p) = _
  rw [he,subrange q (show (0:ℝ) ∈ Icc 0 c.P from ⟨le_rfl,c.pos.le⟩),zero_add]

lemma test_clip {v : H} {w : Point → ℂ} (hv : (⇑v) =ᵐ[volume] w) :
    ⇑(clip 0 c.P v) =ᵐ[volume] (band 0 c.P).indicator w := by
  refine (clip_ae _ _ _).trans ?_
  filter_upwards [hv] with z hz
  by_cases h : z ∈ band 0 c.P <;> simp [h,hz]

variable (d : c.WidthOf U) {C C' : ℝ} {m : ℝ → ℝ}

theorem weighted_test (ho : c.Opened U) (b : Bound volume C (m ∘ d.chart))
    (k : Bound volume C' ((fun s => m s * d.cost s) ∘ d.chart)) (hp : p ∈ c.tests U) :
    ‖k.mul ℂ p.1‖^2 ≤ ‖b.mul ℂ (p.2 (index false))‖^2 := by
  obtain ⟨q,⟨w,hw,hc,hs,h1,h2⟩,rfl⟩ := test_base hp
  obtain ⟨hi,he⟩ := multiply k (test_clip (c := c) h1)
  obtain ⟨hj,hj'⟩ := multiply b (test_clip (c := c) (h2 (index false)))
  rw [transfer_fst,transfer_apply,he,hj']
  apply Cylinder.compare (a := false) hi hj
  filter_upwards [width_finite ho.base false,d.dominates,volume.ae_ne c.P] with x hx hd hn
  have he (y : ℝ) : d.chart (Cylinder.insert false x y) = d.clock (phase c.pos x) := rfl
  by_cases hh : x ∈ Ioc 0 c.P
  · have hb (y : ℝ) : Cylinder.insert false x y ∈ band 0 c.P := hh
    simp only [Cylinder.average,Function.comp_apply,he,indicator_of_mem (hb _),Width.cost,d.u_clock (phase_range _ _),
      integral_const_mul,mul_pow,mul_assoc]
    rw [c.slit_width (show x ∈ Ioo 0 c.P from ⟨hh.1,hh.2.lt_of_ne hn⟩)] at hx hd
    exact mul_le_mul_of_nonneg_left (dominated_slice ho.opens hw hc hs hx hd) (sq_nonneg _)
  · have hb (y : ℝ) : Cylinder.insert false x y ∉ band 0 c.P := hh
    simp [Cylinder.average,hb]

set_option maxHeartbeats 600000 in
theorem weighted (ho : c.Opened U) (b : Bound volume C (m ∘ d.chart))
    (k : Bound volume C' ((fun s => m s * d.cost s) ∘ d.chart)) (v : c.space U) :
    ‖k.mul ℂ v.val‖^2 ≤ ‖b.mul ℂ (c.grad U v (index false))‖^2 := by
  let S : Set State := {p | ‖k.mul ℂ p.1‖^2 ≤ ‖b.mul ℂ (p.2 (index false))‖^2}
  have hl : Continuous (fun p : State => k.mul ℂ p.1) :=
    (k.mul ℂ).continuous.comp continuous_fst
  have hr : Continuous (fun p : State => b.mul ℂ (p.2 (index false))) :=
    (b.mul ℂ).continuous.comp ((PiLp.continuous_apply 2 _ (index false)).comp continuous_snd)
  have hc : IsClosed S := isClosed_le (hl.norm.pow 2) (hr.norm.pow 2)
  have ht : (c.tests U : Set State) ⊆ S := fun _ h => weighted_test d ho b k h
  have hh : (v.val,c.grad U v) ∈ closure (c.tests U : Set State) := c.grad_mem v
  change (v.val,c.grad U v) ∈ S
  exact closure_minimal ht hc hh

lemma local_price (ho : c.Opened U) (hu : UnitArea (c.slit U 0)) (v : c.space U)
    {n q : ℝ → ℝ} (hn : Slice (d.family hu) d.chart v.val n)
    (hq : Slice (d.family hu) d.chart (c.grad U v (index false)) q)
    {A : Set ℝ} (ha : MeasurableSet A) :
    (∫ s in A, n s * d.cost s^2 ∂(d.family hu).base) ≤ ∫ s in A, q s ∂(d.family hu).base := by
  let m := A.indicator (fun _ => (1:ℝ))
  have b : Bound volume 1 (m ∘ d.chart) := by
    refine ⟨((measurable_const.indicator ha).comp d.chart_meas).aestronglyMeasurable,?_⟩
    filter_upwards with z
    by_cases hz : d.chart z ∈ A <;> simp [m,hz]
  have bc : Bound volume (Real.pi / d.c) ((A.indicator d.cost) ∘ d.chart) := by
    refine ⟨((d.cost_meas.indicator ha).comp d.chart_meas).aestronglyMeasurable,?_⟩
    filter_upwards with z
    by_cases hz : d.chart z ∈ A
    · simpa only [Function.comp_apply,indicator_of_mem hz] using d.cost_bound (d.chart z)
    · simp only [Function.comp_apply,indicator_of_notMem hz,abs_zero]
      exact div_nonneg Real.pi_pos.le d.pos.le
  have he : A.indicator d.cost = fun s => m s * d.cost s := by
    funext s
    by_cases hs : s ∈ A <;> simp [m,hs]
  have hl := d.restricted_power hn ha d.cost_meas bc
  have hr := d.restricted_power hq ha measurable_const b
  simp only [one_pow,mul_one] at hr
  rw [← hl,← hr]
  clear hl
  revert bc
  rw [he]
  intro bc
  exact weighted d ho b bc v

theorem vertical (ho : c.Opened U) (hu : UnitArea (c.slit U 0)) (v : c.space U)
    {n q : ℝ → ℝ} (hn : Slice (d.family hu) d.chart v.val n)
    (hq : Slice (d.family hu) d.chart (c.grad U v (index false)) q)
    (hi : Integrable n (d.family hu).base) (hj : Integrable q (d.family hu).base) :
    ∀ᵐ s ∂(d.family hu).base, Real.pi^2*n s ≤ (d.u s)^2*q s := by
  have he := ae_le_of_forall_setIntegral_le (d.charged hi) hj
    (fun _ ha _ => local_price d ho hu v hn hq ha)
  filter_upwards [he] with s hs
  change n s * (Real.pi / d.u s)^2 ≤ q s at hs
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (d.u_pos s))] at hs
  rwa [mul_comm,mul_comm _ (q s)]

theorem trace_exists (ho : c.Opened U) (hu : UnitArea (c.slit U 0)) (v : c.space U) :
    Nonempty (Trace (d.family hu) d.chart v.val (c.grad U v)) := by
  choose q hq hj using fun i : Fin 2 => d.slice_exists hu (c.grad U v i)
  obtain ⟨n,hn,hi⟩ := d.slice_exists hu v.val
  constructor
  refine ⟨n,fun s => q 0 s + q 1 s,⟨hn.meas,hn.pos,hi,(hj 0).add (hj 1),
    Eventually.of_forall fun s => add_nonneg ((hq 0).pos s) ((hq 1).pos s),?_⟩,hn,?_⟩
  · filter_upwards [vertical d ho hu v hn (hq (index false)) hi (hj _)] with s hs
    left
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [← Fin.sum_univ_two (fun i => q i s)]
    exact Finset.single_le_sum (f := fun i => q i s) (fun i _ => (hq i).pos s) (Finset.mem_univ _)
  · intro A ha
    rw [integral_add (hj 0).integrableOn (hj 1).integrableOn,Fin.sum_univ_two,
      (hq 0).localMass ha,(hq 1).localMass ha]


def trace (ho : c.Opened U) (hu : UnitArea (c.slit U 0)) (v : c.space U) :
    Trace (d.family hu) d.chart v.val (c.grad U v) :=
  Classical.choice (trace_exists d ho hu v)

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.weighted
#print axioms FlatContainers.Plane.Roll.Deck.trace_exists
