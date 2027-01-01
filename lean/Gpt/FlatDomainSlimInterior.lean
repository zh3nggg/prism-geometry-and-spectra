import Gpt.FlatDomainBandPlanar

/-!
Run the first cut on the actual augmented planar set. A subset in
the middle of a period sees only the interior layers. We retain the
simultaneous spectral conclusion for the whole cut set.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Cylinder Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y : Region} {P E : ℝ} {n : ℕ}

set_option maxHeartbeats 600000 in
theorem layer (hu : UnitArea U) (hn : 1 ≤ n) (he : S.value U n ≤ E)
    (hp : 0 < P) (hP : Family.Aperture.rate*E < P^2) (hg : ¬ Gap U false P)
    (hm : ∀ z ∈ X, z.1 ∈ Ioo (Real.sqrt (Family.Aperture.rate*E))
      (P-Real.sqrt (Family.Aperture.rate*E))) :
    ∃ Y, Body Y ∧ Y ⊆ U ∧ S.Saved U Y n ∧
      ∃ H, Footprint.Bands (arcs E - 1) H ∧
      volume.real H ≤ Real.sqrt (Footprint.allowance (arcs E - 1)) ∧
      ∀ z ∈ X ∩ Y, z.1 ∈ H := by
  have hv (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) : 18 ≤ S.value U j ∧ S.value U j ≤ E :=
    ⟨(S.lower hu).trans (S.mono hu.toBody le_rfl hj),
      (S.mono hu.toBody hj hj').trans he⟩
  have ho : MonotoneOn (S.value U) (Icc 1 n) :=
    fun _ hi _ _ hij => S.mono hu.toBody hi.1 hij
  have hE := (hv n hn le_rfl).1.trans he
  obtain ⟨d⟩ := exists_width hu.toBody hp hg
  have hc : Chart (d.fold hu) := ⟨d.reciprocal hu,d.trace hu⟩
  have hr : (d.fold hu).Realizes S n E H K :=
    realizes hu.toBody first (fun _ _ => rfl) (lists _ _ first) (hc.geometry hu.toBody) n E
  obtain ⟨p,hp'⟩ := (d.family hu).quantiles (arc_bounds hE).1
  obtain ⟨t,ht,hs⟩ := Family.Aperture.earliest (d.family hu) p (arc_bounds hE).2.2
    (by rwa [d.period hu])
  have hs₀ := Family.Aperture.restricted_bound (d.family hu) p
    (Family.Aperture.before_meas (d.family hu) p t) hs (arc_bounds hE).2.2
  have hw : ((arcs E-1:ℕ):ℝ) ≤ 12*((arcs E-1:ℕ):ℝ)/12 := by linarith
  have hs₁ := Family.Aperture.internal (d.family hu) p hw ht.positive hs
  have hy := (d.fold hu).body hu.toBody ht
  obtain ⟨T,hw,hc⟩ := hr p hp' t ht.positive hy
  refine ⟨_,hy,(d.fold hu).subset,?_,_,Footprint.middle_bands d p t,
    Footprint.middle_length d p hu hs₁,?_⟩
  · intro j hj hj'
    erw [(d.fold hu).area_survivor (p := p) (t := t),sub_sub_cancel,← hw j hj hj']
    exact (Variational.reduction hE hp' ht hv ho hc j hj hj').2
  · rintro z ⟨hz,hz'⟩
    have hh := hm z hz
    have hx : z.1 ∈ Ioo 0 P := ⟨(Real.sqrt_nonneg _).trans_lt hh.1,
      hh.2.trans_le (sub_le_self _ (Real.sqrt_nonneg _))⟩
    apply Footprint.central d p ht.positive (Footprint.core_length d p hs₀) hh
    have ha : p.δ (d.clock (phase hp z.1)) < t := hz'.2
    rw [phase_fixed hp (Ioo_subset_Ioc_self hx)] at ha
    exact ⟨ha,hx⟩

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.layer
end


/-!
Undo the scaling, keeping the estimate on the unnormalized area
removed from the augmented domain. This will pay for the added area.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Cylinder Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y : Region} {P E V : ℝ} {n : ℕ}

lemma no_gap (hp : 0 < P) (h : ∀ x ∈ Ioc 0 P, ∃ y, (x,y) ∈ U) :
    ¬ Gap U false P := by
  rintro ⟨l,hl⟩
  obtain ⟨m,hm⟩ := phase_lift hp l
  obtain ⟨y,hy⟩ := h _ (phase_range hp l)
  refine hl _ hy (-m) ?_
  change phase hp l = _
  rw [Int.cast_neg,neg_mul]
  linarith only [hm]

set_option maxHeartbeats 550000 in
theorem unscale (hu : Body U) (hv : area U = V) (hn : 1 ≤ n) (he : V*S.value U n ≤ E)
    (hp : 0 < P) (hP : V*Family.Aperture.rate*E < P^2)
    (hg : ∀ x ∈ Ioc 0 P, ∃ y, (x,y) ∈ U)
    (hm : ∀ z ∈ X, z.1 ∈ Ioo (Footprint.margin V E) (P-Footprint.margin V E)) :
    ∃ Y, Body Y ∧ Y ⊆ U ∧
      (∀ i, 1 ≤ i → i ≤ n →
        area Y*S.value Y i ≤ (V-(V-area Y)/100)*S.value U i) ∧
      ∃ H, Footprint.Bands (arcs E - 1) H ∧
      volume.real H ≤ Real.sqrt V*Real.sqrt (Footprint.allowance (arcs E - 1)) ∧
      ∀ z ∈ X ∩ Y, z.1 ∈ H := by
  let t := Real.sqrt V
  have hv' : 0 < V := hv ▸ hu.pos
  have ht : 0 < t := Real.sqrt_pos.mpr hv'
  have ht' : t^2 = V := Real.sq_sqrt hv'.le
  have hnorm : normal U = t⁻¹ • U := by rw [normal,hv]
  have hw : UnitArea (t⁻¹ • U) := hnorm ▸ normal_unit hu
  have he' : S.value (t⁻¹ • U) n ≤ E := by rwa [← hnorm,S.value_normal hu hn,hv]
  have hp' : 0 < t⁻¹*P := mul_pos (inv_pos.mpr ht) hp
  have h₀ : Family.Aperture.rate*E < (t⁻¹*P)^2 := by
    rw [mul_pow,inv_pow,lt_inv_mul_iff₀ (sq_pos_of_pos ht),ht',← mul_assoc]
    exact hP
  have h₁ : ¬ Gap (t⁻¹ • U) false (t⁻¹*P) := by
    apply no_gap hp'
    rintro x ⟨hx,hx'⟩
    obtain ⟨y,hy⟩ := hg (t*x) ⟨mul_pos ht hx,(le_inv_mul_iff₀ ht).mp hx'⟩
    exact ⟨t⁻¹*y,_,hy,Prod.ext (inv_mul_cancel_left₀ ht.ne' x) rfl⟩
  have hm' : ∀ z ∈ t⁻¹ • X, z.1 ∈ Ioo (Real.sqrt (Family.Aperture.rate*E))
      (t⁻¹*P-Real.sqrt (Family.Aperture.rate*E)) := by
    rintro _ ⟨z,hz,rfl⟩
    change t⁻¹*z.1 ∈ Ioo _ _
    refine ⟨(lt_inv_mul_iff₀ ht).mpr (hm z hz).1,?_⟩
    rw [lt_sub_iff_add_lt,lt_inv_mul_iff₀ ht,mul_add,mul_inv_cancel_left₀ ht.ne']
    exact lt_sub_iff_add_lt.mp (hm z hz).2
  obtain ⟨W,hw',hs,hc,H,hh,hl,hb⟩ := layer hw hn he' hp' h₀ h₁ hm'
  have hs' : t • W ⊆ U := by
    simpa only [smul_inv_smul₀ ht.ne'] using smul_set_mono (a := t) hs
  refine ⟨_,hw'.scale ht,hs',?_,_,hh.dilate ht,?_,?_⟩
  · intro j hj hj'
    have h := hc j hj hj'
    rw [← hnorm,S.value_normal hu hj,hv] at h
    rw [area_scale ht,mul_comm (t^2),mul_assoc,S.scale hw' ht hj,ht']
    exact h.trans_eq (by ring)
  · rw [Footprint.length_scale ht]
    exact mul_le_mul_of_nonneg_left hl ht.le
  · rintro _ ⟨hx,w,hw'',rfl⟩
    have hh' : w ∈ t⁻¹ • X := ⟨_,hx,inv_smul_smul₀ ht.ne' _⟩
    exact ⟨_,hb w ⟨hh',hw''⟩,rfl⟩

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.unscale
end


/-!
Insert one disjoint auxiliary open rectangle. Its horizontal side
contains a full half-open period. This is purely a planar construction.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Cylinder Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y : Region} {P E V ε : ℝ} {n : ℕ}

lemma rectangle (hp : 0 < P) (hε : 0 < ε) (hε' : ε ≤ 1) (hm : ∀ z ∈ X, 1 < z.2) :
    ∃ B, Body B ∧ Disjoint X B ∧ area B = ε ∧
      ∀ x ∈ Ioc 0 P, ∃ y, (x,y) ∈ X ∪ B := by
  let a := ε/(P+1)
  have ha : 0 < a := div_pos hε (by linarith only [hp])
  have ha' : a ≤ 1 := (div_le_one (by linarith only [hp] : 0 < P+1)).mpr
    (by linarith only [hp,hε'])
  let B : Region := Ioo 0 (P+1) ×ˢ Ioo 0 a
  have hr : volume B ≠ ⊤ ∧ area B = ε := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Ioo 0 (P+1) ×ˢ Ioo 0 a) ≠ ⊤ ∧
      (((volume : Measure ℝ).prod (volume : Measure ℝ))
        (Ioo 0 (P+1) ×ˢ Ioo 0 a)).toReal = _
    have h : 0 < P+1 := by linarith only [hp]
    rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,sub_zero,sub_zero,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal h.le]
    exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      mul_div_cancel₀ _ h.ne'⟩
  refine ⟨B,⟨⟨isOpen_Ioo.prod isOpen_Ioo,hr.1⟩,
    ⟨(P,a/2),⟨hp,lt_add_one _⟩,half_pos ha,half_lt_self ha⟩⟩,?_,hr.2,?_⟩
  · exact disjoint_left.mpr fun z hz hh => (hm z hz).not_ge (hh.2.2.le.trans ha')
  · exact fun x hx => ⟨a/2,Or.inr ⟨⟨hx.1,hx.2.trans_lt (lt_add_one _)⟩,half_pos ha,half_lt_self ha⟩⟩

theorem extended (hx : UnitArea X) (hn : 1 ≤ n) (he : (1+ε)*S.value X n ≤ E)
    (hp : 0 < P) (hP : (1+ε)*Family.Aperture.rate*E < P^2)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hm : ∀ z ∈ X, 1 < z.2)
    (hs : ∀ z ∈ X, z.1 ∈ Ioo (Footprint.margin (1+ε) E) (P-Footprint.margin (1+ε) E)) :
    ∃ B, Body B ∧ Disjoint X B ∧ area B = ε ∧
    ∃ Y, Body Y ∧ Y ⊆ X ∪ B ∧
      (∀ i, 1 ≤ i → i ≤ n →
        area Y*S.value Y i ≤ (1+ε-(1+ε-area Y)/100)*S.value X i) ∧
      ∃ H, Footprint.Bands (arcs E - 1) H ∧
      volume.real H ≤ Real.sqrt (1+ε)*Real.sqrt (Footprint.allowance (arcs E - 1)) ∧
      ∀ z ∈ X ∩ Y, z.1 ∈ H := by
  obtain ⟨B,hb,hd,ha,hg⟩ := rectangle hp hε hε' hm
  have hv : area (X ∪ B) = 1+ε := by rw [area_add hx.toRegular hb.toRegular hd,hx.unit,ha]
  have hi (j : ℕ) : S.value (X ∪ B) j ≤ S.value X j :=
    Dirichlet.antitone hx.toBody subset_union_left j
  have hh : (1+ε)*S.value (X ∪ B) n ≤ E :=
    (mul_le_mul_of_nonneg_left (hi n) (by linarith only [hε])).trans he
  obtain ⟨Y,hy,hY,hc,hl⟩ :=
    unscale (hx.toBody.union hb) hv hn hh hp hP hg hs
  refine ⟨B,hb,hd,ha,Y,hy,hY,?_,hl⟩
  intro i hi' hj
  exact (hc i hi' hj).trans (mul_le_mul_of_nonneg_left (hi i)
    (by linarith only [hε,hy.pos]))

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.extended
