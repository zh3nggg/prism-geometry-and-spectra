import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Gpt.FlatDomainLineFlux
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.Finset.Max

/-!
The half-open interval (0,P] represents each phase exactly once.
Lebesgue integration over arbitrary phase events is the sum over
translated copies of this interval.
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {P x y : ℝ} {A : Set ℝ}

def phase (hp : 0 < P) (x : ℝ) := toIocMod hp 0 x

def sheet (P : ℝ) (A : Set ℝ) (n : ℤ) :=
  (fun x : ℝ => x - (n:ℝ)*P) ⁻¹' (A ∩ Ioc 0 P)

lemma phase_range (hp : 0 < P) (x : ℝ) : phase hp x ∈ Ioc 0 P := by
  simpa [phase] using toIocMod_mem_Ioc hp 0 x

lemma phase_shift (hp : 0 < P) (x : ℝ) (n : ℤ) :
    phase hp (x+(n:ℝ)*P) = phase hp x := by
  simp [phase]

lemma phase_fixed (hp : 0 < P) (hx : x ∈ Ioc 0 P) : phase hp x = x := by
  rw [phase,toIocMod_eq_iff]
  exact ⟨by simpa using hx,0,by simp⟩

lemma phase_lift (hp : 0 < P) (x : ℝ) :
    ∃ n : ℤ, phase hp x + (n:ℝ)*P = x := by
  exact ⟨toIocDiv hp 0 x,by simp [phase]⟩

lemma phase_sheet (hp : 0 < P) {n : ℤ} (hx : x ∈ sheet P A n) :
    phase hp x = x - (n:ℝ)*P := by
  have he := phase_shift hp (x-(n:ℝ)*P) n
  rw [sub_add_cancel,phase_fixed hp hx.2] at he
  exact he

lemma phase_preimage (hp : 0 < P) (A : Set ℝ) :
    phase hp ⁻¹' A = ⋃ n : ℤ, sheet P A n := by
  ext x
  rw [mem_preimage,mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := phase_lift hp x
    refine ⟨n,?_⟩
    change x - (n:ℝ)*P ∈ A ∩ Ioc 0 P
    rw [show x - (n:ℝ)*P = phase hp x by linarith]
    exact ⟨hx,phase_range hp x⟩
  · rintro ⟨n,hn⟩
    rw [phase_sheet hp hn]
    exact hn.1

lemma sheet_meas (P : ℝ) (ha : MeasurableSet A) (n : ℤ) : MeasurableSet (sheet P A n) :=
  (ha.inter measurableSet_Ioc).preimage (measurable_id.sub_const _)

lemma phase_meas (hp : 0 < P) : Measurable (phase hp) := by
  intro A ha
  rw [phase_preimage]
  exact MeasurableSet.iUnion (sheet_meas P ha)

lemma sheet_disjoint (hp : 0 < P) (A : Set ℝ) :
    Pairwise (fun i j => Disjoint (sheet P A i) (sheet P A j)) := by
  intro i j hij
  refine disjoint_left.mpr fun x hi hj => ?_
  have h := (phase_sheet hp hi).symm.trans (phase_sheet hp hj)
  have he : (i:ℝ) = (j:ℝ) := mul_right_cancel₀ hp.ne' (by linarith)
  exact hij (by exact_mod_cast he)

theorem sum_sheets (hp : 0 < P) (ha : MeasurableSet A)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x in phase hp ⁻¹' A, w x) = ∫⁻ t in A ∩ Ioc 0 P, ∑' n : ℤ, w (t+(n:ℝ)*P) := by
  rw [phase_preimage,lintegral_iUnion (sheet_meas P ha) (sheet_disjoint hp A),
    lintegral_tsum (f := fun n : ℤ => fun t => w (t+(n:ℝ)*P)) (fun n => (hw.comp (measurable_id.add_const ((n:ℝ)*P))).aemeasurable)]
  refine tsum_congr fun n => ?_
  have he := (measurePreserving_add_right volume ((n:ℝ)*P)).setLIntegral_comp_preimage
    (sheet_meas P ha n) hw
  have hs : (fun t => t+(n:ℝ)*P) ⁻¹' sheet P A n = A ∩ Ioc 0 P := by
    ext x
    simp [sheet]
  rw [hs] at he
  exact he.symm

lemma phase_ae (hp : 0 < P) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 P), p t) :
    ∀ᵐ x ∂volume, p (phase hp x) := by
  have hh := (ae_restrict_iff' measurableSet_Ioc).mp h
  have hg (n : ℤ) : ∀ᵐ x ∂volume, x-(n:ℝ)*P ∈ Ioc 0 P → p (x-(n:ℝ)*P) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-((n:ℝ)*P))).quasiMeasurePreserving.ae hh
  filter_upwards [ae_all_iff.mpr hg] with x hx
  obtain ⟨n,hn⟩ := phase_lift hp x
  specialize hx n
  rw [show x-(n:ℝ)*P = phase hp x by linarith] at hx
  exact hx (phase_range hp x)

lemma phase_local (hp : 0 < P) (hx : phase hp x < P) :
    phase hp =ᶠ[𝓝 x] fun y => phase hp x + (y-x) := by
  obtain ⟨n,hn⟩ := phase_lift hp x
  have h : Continuous (fun y : ℝ => phase hp x + (y-x)) := by fun_prop
  have hi : phase hp x + (x-x) ∈ Ioo 0 P := by
    simpa using (show phase hp x ∈ Ioo 0 P from ⟨(phase_range hp x).1,hx⟩)
  filter_upwards [h.continuousAt.eventually (isOpen_Ioo.mem_nhds hi)] with y hy
  calc
    phase hp y = phase hp (phase hp x+(y-x)+(n:ℝ)*P) := congrArg _ (by linarith)
    _ = _ := (phase_shift hp _ n).trans (phase_fixed hp (Ioo_subset_Ioc_self hy))

end FlatContainers.Plane.Cylinder
#print axioms FlatContainers.Plane.Cylinder.sum_sheets
#print axioms FlatContainers.Plane.Cylinder.phase_ae
end


/-!
The total width includes all sheets. A missing phase gives a physical
gap. Otherwise openness and compactness give a uniform positive lower
bound, valid even when the planar set is unbounded. Values at infinite
widths are reassigned only on a null set.
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder
open MeasureTheory Set Filter Metric Sob Dirichlet
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {U : Region} {a : Bool} {P x y : ℝ} {w : Point → ℂ}

def total (U : Region) (a : Bool) (P : ℝ) (x : ℝ) :=
  ∑' n : ℤ, width U a (x+(n:ℝ)*P)

lemma total_meas (hu : IsOpen U) (a : Bool) (P : ℝ) : Measurable (total U a P) :=
  Measurable.tsum (fun n => (width_meas hu a).comp (measurable_id.add_const ((n:ℝ)*P)))

lemma width_cut (hu : IsOpen U) (a : Bool) {A : Set ℝ} (ha : MeasurableSet A) :
    volume (U ∩ (coord a ⁻¹' A)) = ∫⁻ x in A, width U a x := by
  let V := U ∩ (coord a ⁻¹' A)
  have hv : MeasurableSet V := hu.measurableSet.inter
    (ha.preimage (coord_lip a).continuous.measurable)
  have he : volume V = ∫⁻ x, width V a x := by
    cases a
    · exact Measure.prod_apply hv
    · exact Measure.prod_apply_symm hv
  rw [← lintegral_indicator ha]
  refine he.trans (lintegral_congr_ae (Eventually.of_forall fun x => ?_))
  by_cases hx : x ∈ A
  · have hh : fibre V a x = fibre U a x := by
      ext y
      simp [fibre,V,hx]
    rw [width,hh,indicator_of_mem hx]
    rfl
  · have hh : fibre V a x = ∅ := by
      ext y
      simp [fibre,V,hx]
    rw [width,hh,measure_empty,indicator_of_notMem hx]

lemma total_cut (hu : IsOpen U) (a : Bool) (hp : 0 < P) {A : Set ℝ} (ha : MeasurableSet A) :
    volume (U ∩ ((phase hp ∘ coord a) ⁻¹' A)) = ∫⁻ t in A ∩ Ioc 0 P, total U a P t :=
  (width_cut hu a (ha.preimage (phase_meas hp))).trans (sum_sheets hp ha (width_meas hu a))

lemma total_finite (hu : Body U) (a : Bool) (hp : 0 < P) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 P), total U a P t ≠ ⊤ := by
  have hh : (∫⁻ t in Ioc 0 P, total U a P t) = volume U := by
    simpa using (total_cut hu.opens a hp MeasurableSet.univ).symm
  exact (ae_lt_top (total_meas hu.opens a P) (hh.trans_ne hu.finite)).mono fun _ h => h.ne

lemma insert_dist (a : Bool) (x y t s : ℝ) :
    dist (insert a t s) (insert a x y) = max (dist t x) (dist s y) := by
  cases a <;> simp [insert,Prod.dist_eq,max_comm]

lemma local_width (hu : IsOpen U) (h : ¬ Gap U a P) (x : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 x, ENNReal.ofReal c ≤ total U a P t := by
  unfold Gap at h
  push Not at h
  obtain ⟨z,hz,n,hn⟩ := h x
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hz)
  let y := coord (!a) z
  have he : insert a (x+(n:ℝ)*P) y = z := by rw [← hn]; exact insert_coord _ _
  refine ⟨r,hr,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with t ht
  have hh : Ioo y (y+r) ⊆ fibre U a (t+(n:ℝ)*P) := by
    intro s hs
    apply hb
    rw [mem_ball,← he,insert_dist,dist_add_right]
    exact max_lt ht (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2])
  calc
    ENNReal.ofReal r = volume (Ioo y (y+r)) := by rw [Real.volume_Ioo,add_sub_cancel_left]
    _ ≤ width U a (t+(n:ℝ)*P) := measure_mono hh
    _ ≤ total U a P t := le_tsum (f := fun j : ℤ => width U a (t+(j:ℝ)*P)) n

theorem uniform_width (hu : IsOpen U) (hp : 0 < P) (h : ¬ Gap U a P) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 P, ENNReal.ofReal c ≤ total U a P t := by
  choose c hc hl using local_width hu h
  let W := fun x => {t | ENNReal.ofReal (c x) ≤ total U a P t}
  obtain ⟨s,_,hs⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) P)).elim_nhds_subcover W
    (fun x _ => hl x)
  obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (hs (show (0:ℝ) ∈ Icc 0 P from ⟨le_rfl,hp.le⟩))
  obtain ⟨t,_,ht⟩ := s.exists_min_image c ⟨x,hx⟩
  refine ⟨c t,hc t,fun z hz => ?_⟩
  obtain ⟨w,hw,hh⟩ := mem_iUnion₂.mp (hs hz)
  exact (ENNReal.ofReal_le_ofReal (ht w hw)).trans hh

structure Width (U : Region) (a : Bool) {P : ℝ} (hp : 0 < P) where
  g : ℝ → ℝ
  measurable : Measurable g
  c : ℝ
  pos : 0 < c
  lower : ∀ t, c ≤ g t
  dominates : ∀ᵐ x ∂volume, (width U a x).toReal ≤ g (phase hp x)
  distribution : (volume.restrict U).map (phase hp ∘ coord a) =
    (volume.restrict (Ioc 0 P)).withDensity (fun t => ENNReal.ofReal (g t))

theorem exists_width (hu : Body U) (hp : 0 < P) (h : ¬ Gap U a P) :
    Nonempty (Width U a hp) := by
  obtain ⟨c,hc,hl⟩ := uniform_width hu.opens hp h
  let g (t : ℝ) := max c (total U a P t).toReal
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 P), ENNReal.ofReal (g t) = total U a P t := by
    filter_upwards [total_finite hu a hp,ae_restrict_mem measurableSet_Ioc] with t ht hi
    have hh := ENNReal.toReal_mono ht (hl t (Ioc_subset_Icc_self hi))
    rw [ENNReal.toReal_ofReal hc.le] at hh
    unfold g
    rw [max_eq_right hh,ENNReal.ofReal_toReal ht]
  refine ⟨⟨g,measurable_const.max (total_meas hu.opens a P).ennreal_toReal,c,hc,
    fun _ => le_max_left _ _,?_,?_⟩⟩
  · filter_upwards [phase_ae hp (total_finite hu a hp)] with x hx
    obtain ⟨n,hn⟩ := phase_lift hp x
    have hh : width U a x ≤ total U a P (phase hp x) := by
      have hh := le_tsum (f := fun j : ℤ => width U a (phase hp x+(j:ℝ)*P)) n
      rw [hn] at hh
      exact hh
    exact (ENNReal.toReal_mono hx hh).trans (le_max_right _ _)
  · ext A ha
    have hm := (phase_meas hp).comp (coord_lip a).continuous.measurable
    rw [Measure.map_apply hm ha,Measure.restrict_apply (ha.preimage hm),inter_comm,
      total_cut hu.opens a hp ha,withDensity_apply _ ha]
    rw [← Measure.restrict_restrict ha]
    exact lintegral_congr_ae (ae_restrict_of_ae (he.mono fun _ h => h.symm))

end FlatContainers.Plane.Cylinder
#print axioms FlatContainers.Plane.Cylinder.uniform_width
#print axioms FlatContainers.Plane.Cylinder.exists_width
end
