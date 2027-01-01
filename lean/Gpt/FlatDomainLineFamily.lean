import Gpt.FlatDomainLineClock
import Gpt.FlatDomainSobCircle
import Gpt.FlatDomainSobArc

/-!
The reciprocal parametrization is normalized by the occupied area.
The representative that jumps at a seam has a Lipschitz bound in
the circular metric. All partition tents composed with it are thus
continuous across every seam.
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder
open MeasureTheory Set Filter Metric Sob Dirichlet
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {U : Region} {a : Bool} {P x y : ℝ} {w : Point → ℂ}

open Sections
namespace Width
variable {hp : 0 < P} (d : Width U a hp)

lemma integrable_square (hu : Body U) :
    IntegrableOn (fun s => d.u s^2) (Icc 0 d.B) := by
  apply (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
  refine ⟨(d.u_meas.pow_const 2).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => sq_nonneg (d.u s))).mpr
  have he := congrArg (fun μ : Measure ℝ => μ univ) d.chart_map
  simp only [Measure.map_apply d.chart_meas MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at he
  exact he.symm.trans_lt hu.finite.lt_top

lemma convert_mass {h : ℝ → ℝ} (hm : Measurable h) (hh : ∀ s, 0 ≤ h s) :
    ((volume.restrict (Ioc 0 d.B)).withDensity (fun s => ENNReal.ofReal (h s))).real univ =
      ∫ s in Ioc 0 d.B, h s := by
  rw [withDensity_real_apply_eq_integral hm.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ _ => ENNReal.ofReal_lt_top)
    MeasurableSet.univ.nullMeasurableSet,setIntegral_univ]
  simp only [ENNReal.toReal_ofReal (hh _)]

lemma total_mass (hu : UnitArea U) : (∫ s in Ioc 0 d.B, d.u s^2) = 1 := by
  rw [← d.convert_mass (d.u_meas.pow_const 2) (fun _ => sq_nonneg _),← d.chart_map,
    Measure.real,Measure.map_apply d.chart_meas MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ]
  exact hu.unit

def family (hu : UnitArea U) : Family where
  B := d.B
  B_pos := d.B_pos
  u := d.u
  measurable := d.u_meas
  positive := fun s _ => d.u_pos s
  square := d.integrable_square hu.toBody
  total := d.total_mass hu

lemma period (hu : UnitArea U) : (d.family hu).length = P := by
  change (∫ s in Ioc 0 d.B, d.u s) = P
  rw [← d.convert_mass d.u_meas (fun s => (d.u_pos s).le),d.plain_map,
    Measure.real,Measure.map_apply d.clock_lip.continuous.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hp.le]

lemma occupied (hu : UnitArea U) {A : Set ℝ} (ha : MeasurableSet A) :
    area (U ∩ d.chart ⁻¹' A) = (d.family hu).occupied.real A := by
  have he : (d.family hu).occupied = (volume.restrict U).map d.chart := d.chart_map.symm
  rw [he,Measure.real,Measure.map_apply d.chart_meas ha,
    Measure.restrict_apply (ha.preimage d.chart_meas),inter_comm]
  rfl

lemma corner {n m : ℤ} (h : n < m) (hx : phase hp x + (n:ℝ)*P = x)
    (hy : phase hp y + (m:ℝ)*P = y) :
    d.clock (phase hp y) + (d.B - d.clock (phase hp x)) ≤ (d.K:ℝ)*dist x y := by
  have hn : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show n+1 ≤ m by omega)
  have he : phase hp y + (P - phase hp x) ≤ dist x y := by
    rw [dist_comm,Real.dist_eq]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hn hp.le]) (le_abs_self _)
  have h1 := d.clock_control (phase_range hp y).1.le
  have h2 := d.clock_control (phase_range hp x).2
  unfold B
  linarith [d.clock_zero,mul_le_mul_of_nonneg_left he d.K.coe_nonneg]

lemma wrapped (x y : ℝ) :
    |d.clock (phase hp x) - d.clock (phase hp y)| ≤ (d.K:ℝ)*dist x y ∨
    d.clock (phase hp x) + (d.B - d.clock (phase hp y)) ≤ (d.K:ℝ)*dist x y ∨
    d.clock (phase hp y) + (d.B - d.clock (phase hp x)) ≤ (d.K:ℝ)*dist x y := by
  obtain ⟨n,hx⟩ := phase_lift hp x
  obtain ⟨m,hy⟩ := phase_lift hp y
  rcases lt_trichotomy n m with h|rfl|h
  · exact Or.inr (Or.inr (d.corner h hx hy))
  · left
    have he : dist (phase hp x) (phase hp y) = dist x y := by
      rw [← dist_add_right (phase hp x) (phase hp y) ((n:ℝ)*P),hx,hy]
    rw [← Real.dist_eq,← he]
    exact d.clock_lip.dist_le_mul _ _
  · right
    left
    rw [dist_comm]
    exact d.corner h hy hx

def circle : Circle d.B d.chart where
  K := d.K
  range := fun z => Ioc_subset_Icc_self (d.clock_mem (phase_range hp (coord a z)))
  close := by
    intro z t
    have hh : dist (coord a z) (coord a t) ≤ dist z t := by
      simpa using (coord_lip a).dist_le_mul z t
    have he := mul_le_mul_of_nonneg_left hh d.K.coe_nonneg
    rcases d.wrapped (coord a z) (coord a t) with h|h|h
    · exact Or.inl (h.trans he)
    · exact Or.inr (Or.inl (h.trans he))
    · exact Or.inr (Or.inr (h.trans he))

lemma section_at (s : ℝ) (hs : s ∈ Ioo 0 d.B) :
    ∃ l : ℝ, ∀ z ∈ U, ∀ j : ℤ, coord a z = l + (j:ℝ)*P → d.chart z = s := by
  obtain ⟨l,hl,he⟩ := d.onto (Ioo_subset_Icc_self hs)
  have h0 : 0 < l := d.strict.lt_iff_lt.mp (by rw [d.clock_zero,he]; exact hs.1)
  refine ⟨l,fun z _ j hz => ?_⟩
  change d.clock (phase hp (coord a z)) = s
  rw [hz,phase_shift,phase_fixed hp ⟨h0,hl.2⟩,he]

def fold (hu : UnitArea U) : Fold U a P where
  f := d.family hu
  period := d.period hu
  chart := d.chart
  occupied := fun _ h => d.occupied hu h
  continuous := fun p => (d.circle.delta p).continuous.continuousOn
  section_at := d.section_at

end Width
end FlatContainers.Plane.Cylinder
#print axioms FlatContainers.Plane.Cylinder.Width.fold
end


/-!
Almost-everywhere speed and nonsingularity of the plane chart. These
statements concern full-plane Lebesgue measure, without restriction to
the domain used to define the widths.
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder
open MeasureTheory Set Filter Metric Sob Dirichlet
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {U : Region} {a : Bool} {P x y : ℝ} {w : Point → ℂ}

def linear (a : Bool) : Point →L[ℝ] ℝ :=
  if a then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ

lemma linear_coord (a : Bool) (x : Point) :
    HasFDerivAt (coord a) (linear a) x := by
  cases a
  · exact (linear false).hasFDerivAt
  · exact (linear true).hasFDerivAt

lemma coordinate_sq (a : Bool) (s : ℝ) :
    ∑ i, ((s • linear a) (axes i))^2 = s^2 := by
  cases a <;> simp [Fin.sum_univ_two,axes,linear]

open Sections
namespace Width
variable {hp : 0 < P} (d : Width U a hp)

lemma chart_ae {p : ℝ → Prop} (h : ∀ᵐ s ∂volume.restrict (Ioc 0 d.B), p s) :
    ∀ᵐ z ∂volume, p (d.chart z) := by
  rw [← d.clock_map] at h
  have hh := ae_of_ae_map d.clock_lip.continuous.measurable.aemeasurable h
  rw [ae_withDensity_iff d.speed_meas.ennreal_ofReal] at hh
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 P), p (d.clock t) :=
    hh.mono fun t ht => ht (ENNReal.ofReal_pos.mpr (d.speed_pos t)).ne'
  exact (project a).ae (phase_ae hp he)

lemma nonsingular (hu : UnitArea U) :
    (volume.map d.chart) ≪ (d.family hu).base := by
  apply Measure.AbsolutelyContinuous.mk
  intro A ha hh
  rw [Measure.map_apply d.chart_meas ha]
  have h : ∀ᵐ s ∂volume.restrict (Ioc 0 d.B), s ∉ A := by
    simp only [ae_iff,not_not,Set.ofPred_mem_eq]
    exact hh
  simpa only [ae_iff,not_not,Set.preimage] using d.chart_ae h

lemma deriv_base : ∀ᵐ x ∂volume, HasDerivAt (d.clock ∘ phase hp) (d.speed (phase hp x)) x := by
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 P), HasDerivAt d.clock (d.speed t) t :=
    ae_restrict_of_ae d.clock_deriv
  have hs : ∀ᵐ t ∂volume.restrict (Ioc 0 P), t ≠ P := volume.restrict _ |>.ae_ne P
  filter_upwards [phase_ae hp he,phase_ae hp hs] with x hx h1
  have hl := phase_local hp ((phase_range hp x).2.lt_of_ne h1)
  have h : HasDerivAt (phase hp) 1 x :=
    (((hasDerivAt_id' x).sub_const x).const_add _).congr_of_eventuallyEq hl
  have hh := hx.comp x h
  rw [mul_one] at hh
  exact hh

lemma derivative : ∀ᵐ z ∂volume, HasFDerivAt d.chart
    (d.speed (phase hp (coord a z)) • linear a) z := by
  filter_upwards [(project a).ae d.deriv_base] with z hz
  exact hz.comp_hasFDerivAt z (linear_coord a z)

lemma speed_eq : ∀ᵐ z ∂volume, ∑ i, D (axes i) d.chart z ^ 2 = (d.u (d.chart z)^2)⁻¹ := by
  filter_upwards [d.derivative] with z hz
  simp only [D,hz.fderiv,coordinate_sq]
  change d.speed (phase hp (coord a z)) ^ 2 =
    (d.u (d.clock (phase hp (coord a z)))^2)⁻¹
  rw [d.u_clock (phase_range _ _),speed,inv_pow]

def reciprocal (hu : UnitArea U) : Reciprocal volume axes (d.family hu) d.chart where
  toCircle := d.circle
  diff := d.derivative.mono fun _ h => h.differentiableAt
  fibres := fun t => d.chart_ae ((volume.restrict _).ae_ne t)
  speed := d.speed_eq

end Width
end FlatContainers.Plane.Cylinder
#print axioms FlatContainers.Plane.Cylinder.Width.nonsingular
#print axioms FlatContainers.Plane.Cylinder.Width.reciprocal
end
