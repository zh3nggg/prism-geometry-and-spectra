import Gpt.FlatDomainGapPenalty
import Mathlib.Algebra.Order.Field.Pointwise
import Mathlib.MeasureTheory.Integral.Indicator

/-!
A finite union of open intervals. The length budget is the measure
of the union, with overlaps counted once.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll
open scoped ENNReal NNReal Topology Pointwise

variable {U W : Region} {H : Set ℝ} {a t E V L L' : ℝ} {N : ℕ}

def Bands (N : ℕ) (H : Set ℝ) : Prop :=
  ∃ l r : Fin N → ℝ, H = ⋃ i, Ioo (l i) (r i)

def lost (U : Region) (H : Set ℝ) : ℝ :=
  area (U \ Prod.fst ⁻¹' H)

lemma Bands.opened (h : Bands N H) : IsOpen H := by
  obtain ⟨l,r,rfl⟩ := h
  exact isOpen_iUnion fun _ => isOpen_Ioo

lemma Bands.finite (h : Bands N H) : volume H ≠ ⊤ := by
  obtain ⟨l,r,rfl⟩ := h
  refine measure_ne_top_of_subset (iUnion_mono (fun _ => Ioo_subset_Icc_self)) ?_
  exact (isCompact_iUnion (fun _ => isCompact_Icc)).measure_lt_top.ne

lemma Bands.dilate (h : Bands N H) (ht : 0 < t) : Bands N (t • H) := by
  obtain ⟨l,r,rfl⟩ := h
  refine ⟨fun i => t*l i,fun i => t*r i,?_⟩
  simp only [smul_set_iUnion,LinearOrderedField.smul_Ioo ht]

lemma Bands.shift (h : Bands N H) (a : ℝ) : Bands N (a +ᵥ H) := by
  obtain ⟨l,r,rfl⟩ := h
  refine ⟨fun i => a+l i,fun i => a+r i,?_⟩
  rw [vadd_set_iUnion]
  exact iUnion_congr fun i => (OrderIso.addLeft a).image_Ioo (l i) (r i)

lemma length_scale (ht : 0 < t) (H : Set ℝ) :
    volume.real (t • H) = t*volume.real H := by
  simp only [measureReal_def,Measure.addHaar_smul_of_nonneg volume ht.le,
    Module.finrank_self,pow_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le]

lemma length_shift (a : ℝ) (H : Set ℝ) :
    volume.real (a +ᵥ H) = volume.real H := by
  rw [measureReal_def,measure_vadd]
  rfl

lemma lost_scale (ht : 0 < t) (U : Region) (H : Set ℝ) :
    lost (t • U) (t • H) = t^2*lost U H := by
  have he : t • U \ Prod.fst ⁻¹' (t • H) = t • (U \ Prod.fst ⁻¹' H) := by
    ext z
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hh⟩
      exact ⟨y,⟨hy,fun h => hh ⟨_,h,rfl⟩⟩,rfl⟩
    · rintro ⟨y,⟨hy,hh⟩,rfl⟩
      refine ⟨⟨y,hy,rfl⟩,?_⟩
      rintro ⟨s,hs,he⟩
      have hz : s = y.1 := mul_left_cancel₀ ht.ne' he
      exact hh (show y.1 ∈ H from hz ▸ hs)
  rw [lost,he,area_scale ht]
  rfl

lemma lost_shift (z : Point) (U : Region) (H : Set ℝ) :
    lost (z +ᵥ U) (z.1 +ᵥ H) = lost U H := by
  have he : (z +ᵥ U) \ Prod.fst ⁻¹' (z.1 +ᵥ H) = z +ᵥ (U \ Prod.fst ⁻¹' H) := by
    ext w
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hh⟩
      exact ⟨y,⟨hy,fun h => hh ⟨_,h,rfl⟩⟩,rfl⟩
    · rintro ⟨y,⟨hy,hh⟩,rfl⟩
      refine ⟨⟨y,hy,rfl⟩,?_⟩
      rintro ⟨s,hs,he⟩
      have hz : s = y.1 := add_left_cancel he
      exact hh (show y.1 ∈ H from hz ▸ hs)
  rw [lost,he,area_translate]
  rfl

lemma lost_mono (h : U ⊆ W) (hw : Body W) (H : Set ℝ) :
    lost U H ≤ lost W H :=
  measureReal_mono (sdiff_subset_sdiff h Subset.rfl)
    (measure_ne_top_of_subset sdiff_subset hw.finite)

end FlatContainers.Plane.Footprint
end


/-!
The retained set in reciprocal coordinates is a neighborhood of the
partition endpoints. In physical coordinates this requires at most
one more interval than the number of partition arcs.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll Cylinder
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {a : Bool} {P t E : ℝ} {hp : 0 < P} {N : ℕ}
    (d : Width U a hp) (p : Partition d.B N)

def core (t : ℝ) := d.clock ⁻¹' {s | p.δ s < t} ∩ Ioo 0 P

lemma core_iff {x : ℝ} (hx : x ∈ Ioo 0 P) :
    p.δ (d.clock x) < t ↔
      ∃ i : Fin (N+1), p.edge i-t < d.clock x ∧ d.clock x < p.edge i+t := by
  obtain ⟨i,hi,hh⟩ := p.cover (d.clock_mem (Ioo_subset_Ioc_self hx))
  rw [p.delta_on hi hh]
  constructor
  · intro h
    rcases min_lt_iff.mp h with h|h
    · exact ⟨⟨i,by omega⟩,by dsimp; linarith only [hh.1,h],by dsimp; linarith only [h]⟩
    · exact ⟨⟨i+1,by omega⟩,by dsimp; linarith only [h],by dsimp; linarith only [h,hh.2]⟩
  · rintro ⟨k,hl,hr⟩
    rcases le_or_gt k.val i with h|h
    · exact lt_of_le_of_lt (min_le_left _ _)
        (by linarith only [hr,p.mono h hi.le])
    · exact lt_of_le_of_lt (min_le_right _ _)
        (by linarith only [hl,p.mono (show i+1 ≤ k.val from h) (by omega)])

lemma to_back (x s : ℝ) (hx : x ∈ Ioo 0 P) :
    (d.back s < x ↔ s < d.clock x) ∧ (x < d.back s ↔ d.clock x < s) := by
  have h₀ : 0 < d.clock x := d.clock_zero ▸ d.strict hx.1
  have h₁ : d.clock x < d.B := d.strict hx.2
  rw [← d.strict.lt_iff_lt (a := d.back s),← d.strict.lt_iff_lt (a := x),d.clock_back]
  simp [lt_min_iff,max_lt_iff,min_lt_iff,lt_max_iff,h₀,h₁,h₀.not_gt,h₁.not_gt]

lemma core_bands (t : ℝ) : Bands (N+1) (core d p t) := by
  refine ⟨fun i => d.back (p.edge i-t),fun i => d.back (p.edge i+t),?_⟩
  ext x
  constructor
  · rintro ⟨h,hx⟩
    obtain ⟨i,hl,hr⟩ := (core_iff d p hx).mp h
    exact mem_iUnion.mpr ⟨i,(to_back d _ _ hx).1.mpr hl,(to_back d _ _ hx).2.mpr hr⟩
  · intro h
    obtain ⟨i,hl,hr⟩ := mem_iUnion.mp h
    have hh : d.back (p.edge i+t) ≤ P := d.strict.le_iff_le.mp
      ((d.clock_back _).trans_le (min_le_left _ _))
    have hx : x ∈ Ioo 0 P := ⟨(d.back_nonneg _).trans_lt hl,hr.trans_le hh⟩
    exact ⟨(core_iff d p hx).mpr ⟨i,(to_back d _ _ hx).1.mp hl,
      (to_back d _ _ hx).2.mp hr⟩,hx⟩

lemma core_length (hl : (∫ s in {s | p.δ s < t}, d.u s ∂volume.restrict (Ioc 0 d.B))^2 ≤
    Family.Aperture.rate*E) :
    volume.real (core d p t) ≤ Real.sqrt (Family.Aperture.rate*E) := by
  have h := d.available (measurableSet_lt p.continuous.measurable
    (show Measurable (fun _ : ℝ => t) from measurable_const))
  apply (measureReal_mono (inter_subset_inter Subset.rfl Ioo_subset_Ioc_self)
    (measure_ne_top_of_subset inter_subset_right (by finiteness))).trans
  exact h.trans_le (le_sqrt_of_sq_le hl)

end FlatContainers.Plane.Footprint
#print axioms FlatContainers.Plane.Footprint.core_bands
#print axioms FlatContainers.Plane.Footprint.core_length
end


/-!
Empty margins at both ends allow the endpoint layers to be excluded.
Only N minus one interior endpoints contribute to the reciprocal bound.
-/
noncomputable section
namespace FlatContainers.Sections.Family.Aperture
open Real MeasureTheory Set Filter Slices
open scoped ENNReal NNReal Topology

variable {N : ℕ} {E t : ℝ} (f : Family) (p : Partition f.B N)

def improved : ℝ := cost*13/36

lemma improved_lt : improved < 5/12 := by
  unfold improved
  have hh := smaller
  unfold rate at hh
  linarith only [hh]

theorem earliest (he : (N:ℝ) ≤ E/8) (hl : rate*E < f.length^2) :
    ∃ t, f.GoodCut p t ∧ NoCut (mass (f.occupied.restrict (before f p t)) p.δ) := by
  let A := {r : ℝ | 0 < r ∧ 10/3 ≤ mass f.occupied p.δ r * Real.sinh (3*r/2)^2}
  have hA : A.Nonempty := by
    by_contra h
    have hh : NoCut (mass (f.occupied.restrict univ) p.δ) := by
      rw [Measure.restrict_univ]
      exact fun r hr => lt_of_not_ge (fun he' => h ⟨r,hr,he'⟩)
    have h' := restricted_bound f p MeasurableSet.univ hh he
    rw [setIntegral_univ] at h'
    exact hl.not_ge h'
  let t := sInf A
  have h0 : 0 ≤ t := le_csInf hA (fun _ ha => ha.1.le)
  have hb : BddBelow A := ⟨0,fun _ ha => ha.1.le⟩
  have hm : 10/3 ≤ mass f.occupied p.δ t * Real.sinh (3*t/2)^2 := by
    let B := {r : ℝ | 10/3 ≤ mass f.occupied p.δ t * Real.sinh (3*r/2)^2}
    have hc : IsClosed B := isClosed_le continuous_const (by fun_prop)
    have hi : A ⊆ B := by
      intro r hr
      have ht : t ≤ r := csInf_le hb hr
      exact hr.2.trans (mul_le_mul_of_nonneg_right
        (measureReal_mono (fun _ h => ht.trans h)) (sq_nonneg _))
    exact closure_minimal hi hc (csInf_mem_closure hA hb)
  have ht : 0 < t := h0.lt_of_ne (by intro h; rw [← h] at hm; norm_num at hm)
  have hp : 0 < mass f.occupied p.δ t :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm) (sq_nonneg _)
  refine ⟨t,⟨ht,hp,f.mass_lt p ht,hm,f.gap p ht hp⟩,
    ?_⟩
  intro r hr
  unfold mass
  rw [measureReal_restrict_apply (measurableSet_le measurable_const p.continuous.measurable)]
  rcases lt_or_ge r t with h|h
  · have hh : mass f.occupied p.δ r * Real.sinh (3*r/2)^2 < 10/3 :=
      lt_of_not_ge (fun hh => h.not_ge (csInf_le hb (show r ∈ A from ⟨hr,hh⟩)))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (measureReal_mono inter_subset_left) (sq_nonneg _)) hh
  · have hz : {s | r ≤ p.δ s} ∩ before f p t = ∅ :=
      eq_empty_of_forall_notMem fun _ hs => hs.2.not_ge (h.trans hs.1)
    rw [hz,measureReal_empty,zero_mul]
    norm_num

def inner (t : ℝ) := before f p t ∩ Ioo t (f.B-t)

lemma inner_meas (t : ℝ) : MeasurableSet (inner f p t) :=
  (before_meas f p t).inter measurableSet_Ioo

lemma distance {s : ℝ} (ht : 0 < t) (hs : s ∈ inner f p t) :
    ∃ i : Fin (N-1), p.δ s = |s-p.edge (i.val+1)| := by
  have hm : s ∈ Ioc 0 f.B := ⟨ht.trans hs.2.1,by linarith only [ht,hs.2.2]⟩
  obtain ⟨i,hi,hh⟩ := p.cover hm
  have hl : p.δ s < t := hs.1
  rcases le_total (s-p.edge i) (p.edge (i+1)-s) with h|h
  · have he := (p.delta_on hi hh).trans (min_eq_left h)
    have h₀ : i ≠ 0 := by
      intro hi
      rw [hi,p.start,sub_zero] at he
      linarith only [hs.2.1,he,hl]
    refine ⟨⟨i-1,by omega⟩,?_⟩
    rw [show (⟨i-1,by omega⟩ : Fin (N-1)).val + 1 = i by dsimp; omega,
      abs_of_nonneg (sub_nonneg.mpr hh.1.le),he]
  · have he := (p.delta_on hi hh).trans (min_eq_right h)
    have h₀ : i+1 ≠ N := by
      intro hi
      rw [hi,p.stop] at he
      linarith only [hs.2.2,he,hl]
    refine ⟨⟨i,by omega⟩,?_⟩
    show p.δ s = |s-p.edge (i+1)|
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hh.2),he]

lemma interior_dist (ht : 0 < t) (r : ℝ) (hr : 0 ≤ r) :
    (f.base.restrict (inner f p t)).real {s | p.δ s ≤ r} ≤ 2*((N-1:ℕ):ℝ)*r := by
  let D := fun i : Fin (N-1) => Icc (p.edge (i.val+1)-r) (p.edge (i.val+1)+r)
  have he : {s | p.δ s ≤ r} ∩ inner f p t ⊆ ⋃ i, D i := by
    rintro s ⟨h,hs⟩
    obtain ⟨i,hi⟩ := distance f p ht hs
    have hh := abs_le.mp (hi.symm.trans_le h)
    exact mem_iUnion.mpr ⟨i,by linarith only [hh.1],by linarith only [hh.2]⟩
  have hm (i : Fin (N-1)) : f.base.real (D i) ≤ 2*r := by
    rw [base,measureReal_restrict_apply' measurableSet_Ioc]
    refine (measureReal_mono inter_subset_left (by unfold D; finiteness)).trans ?_
    unfold D
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by linarith)
  rw [measureReal_restrict_apply (measurableSet_le p.continuous.measurable measurable_const)]
  refine (measureReal_mono he).trans ?_
  have h := measureReal_biUnion_finset_le (μ := f.base) (Finset.univ : Finset (Fin (N-1))) D
  simp only [Finset.mem_univ,iUnion_true] at h
  refine h.trans ((Finset.sum_le_sum (fun i _ => hm i)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem interior_bound {A : Set ℝ} (ha : MeasurableSet A)
    (hn : NoCut (mass (f.occupied.restrict A) p.δ)) (he : ((N-1:ℕ):ℝ) ≤ E/12)
    (hd : ∀ r ≥ 0, (f.base.restrict A).real {s | p.δ s ≤ r} ≤ 2*((N-1:ℕ):ℝ)*r) :
    (∫ s in A, f.u s ∂f.base)^2 ≤ improved*E := by
  let v := fun s => weight (p.δ s)
  let h := ∫ s in A, f.u s ∂f.base
  have hc : Continuous v := weight_cont.comp p.continuous
  have hw := hc.inv₀ (fun _ => (weight_pos _).ne')
  have hv := f.continuous_integrable hc
  have hr := (f.continuous_integrable hw).1
  have hU : (∫ s in A, f.u s^2*v s ∂f.base) ≤ cost := by
    have hu : (f.occupied.restrict A).real univ ≤ 1 := by
      rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
      exact (measureReal_mono (subset_univ A)).trans f.occupied_univ.le
    have hh := weighted_mass hv.2.1.integrableOn hu hn
    have id := f.integral_occupied (A.indicator v)
    have hs : (fun s => f.u s^2 * A.indicator v s) = A.indicator (fun s => f.u s^2*v s) := by
      funext s
      by_cases h : s ∈ A <;> simp [h]
    rw [hs,integral_indicator ha,integral_indicator ha] at id
    exact id.ge.trans hh
  have hW : (∫ s in A, (v s)⁻¹ ∂f.base) ≤ 13*E/36 := by
    have hh := reciprocal_mass (hr.integrableOn (s := A)) hd
    exact hh.trans (by linarith only [he])
  have hh (s : ℝ) :
      2*h*cost*f.u s ≤ h^2*(f.u s^2*v s)+cost^2*(v s)⁻¹ := by
    apply le_of_mul_le_mul_right _ (show 0 < v s from weight_pos _)
    rw [add_mul,mul_assoc (cost^2),inv_mul_cancel₀ (weight_pos _).ne']
    linarith only [sq_nonneg (h*f.u s*v s-cost)]
  have hi := hv.2.2.integrableOn (s := A)
  have hj := hr.integrableOn (s := A)
  have hz := integral_mono (f.integrable.integrableOn.const_mul (2*h*cost))
    ((hi.const_mul (h^2)).add (hj.const_mul (cost^2))) hh
  simp only [Pi.add_apply] at hz
  rw [integral_const_mul,
    integral_add (hi.const_mul (h^2)) (hj.const_mul (cost^2)),
    integral_const_mul,integral_const_mul] at hz
  simp only [Pi.inv_apply] at hz
  change 2*h*cost*h ≤ _ at hz
  change h^2 ≤ improved*E
  apply le_of_mul_le_mul_right _ cost_pos
  unfold improved
  linarith only [hz,mul_le_mul_of_nonneg_left hU (sq_nonneg h),
    mul_le_mul_of_nonneg_left hW (sq_nonneg cost)]

theorem internal (he : ((N-1:ℕ):ℝ) ≤ E/12) (ht : 0 < t)
    (hn : NoCut (mass (f.occupied.restrict (before f p t)) p.δ)) :
    (∫ s in inner f p t, f.u s ∂f.base)^2 ≤ improved*E := by
  apply interior_bound f p (inner_meas f p t) _ he (interior_dist f p ht)
  intro r hr
  have h := hn r hr
  unfold mass at h ⊢
  rw [measureReal_restrict_apply (measurableSet_le measurable_const p.continuous.measurable)]
    at h ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (measureReal_mono (inter_subset_inter Subset.rfl inter_subset_left)) (sq_nonneg _)) h

end FlatContainers.Sections.Family.Aperture
#print axioms FlatContainers.Sections.Family.Aperture.improved_lt
#print axioms FlatContainers.Sections.Family.Aperture.internal
end


/-!
Physical middle of the retained set. The end layers are contained
in the two empty margins of the inserted planar competitor.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll Cylinder
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {a : Bool} {P t E L : ℝ} {hp : 0 < P} {N : ℕ}
    (d : Width U a hp) (p : Partition d.B N)

def middle (t : ℝ) :=
  core d p t ∩ d.clock ⁻¹' Ioo t (d.B-t)

lemma middle_bands (t : ℝ) : Bands (N-1) (middle d p t) := by
  let l := fun i : Fin (N-1) => max t (p.edge (i.val+1)-t)
  let r := fun i : Fin (N-1) => min (d.B-t) (p.edge (i.val+1)+t)
  refine ⟨fun i => d.back (l i),fun i => d.back (r i),?_⟩
  ext x
  constructor
  · rintro ⟨⟨h,hx⟩,hl,hr⟩
    obtain ⟨i,hi,hi'⟩ := (core_iff d p hx).mp h
    have h₀ : i.val ≠ 0 := by
      intro hz
      rw [hz,p.start,zero_add] at hi'
      exact hl.not_ge hi'.le
    have h₁ : i.val ≠ N := by
      intro hz
      rw [hz,p.stop] at hi
      exact hr.not_ge hi.le
    let j : Fin (N-1) := ⟨i.val-1,by omega⟩
    have hj : j.val+1 = i.val := by dsimp [j]; omega
    refine mem_iUnion.mpr ⟨j,(to_back d _ _ hx).1.mpr ?_,(to_back d _ _ hx).2.mpr ?_⟩
    · unfold l
      rw [hj]
      exact max_lt hl hi
    · unfold r
      rw [hj]
      exact lt_min hr hi'
  · intro h
    obtain ⟨i,hl,hr⟩ := mem_iUnion.mp h
    have hh : d.back (r i) ≤ P := d.strict.le_iff_le.mp
      ((d.clock_back _).trans_le (min_le_left _ _))
    have hx : x ∈ Ioo 0 P := ⟨(d.back_nonneg _).trans_lt hl,hr.trans_le hh⟩
    have hs := max_lt_iff.mp ((to_back d _ _ hx).1.mp hl)
    have ht := lt_min_iff.mp ((to_back d _ _ hx).2.mp hr)
    exact ⟨⟨(core_iff d p hx).mpr ⟨⟨i.val+1,by omega⟩,hs.2,ht.2⟩,hx⟩,hs.1,ht.1⟩

lemma middle_length (hu : UnitArea U)
    (hl : (∫ s in Family.Aperture.inner (d.family hu) p t, d.u s ∂volume.restrict (Ioc 0 d.B))^2 ≤
      Family.Aperture.improved*E) :
    volume.real (middle d p t) ≤ Real.sqrt (Family.Aperture.improved*E) := by
  have h := d.available (Family.Aperture.inner_meas (d.family hu) p t)
  have he : middle d p t ⊆ d.clock ⁻¹' Family.Aperture.inner (d.family hu) p t ∩ Ioc 0 P :=
    fun _ hx => ⟨⟨hx.1.1,hx.2⟩,Ioo_subset_Ioc_self hx.1.2⟩
  exact (measureReal_mono he (measure_ne_top_of_subset inter_subset_right
    (by finiteness))).trans (h.trans_le (le_sqrt_of_sq_le hl))

lemma central {x : ℝ} (ht : 0 < t) (hl : volume.real (core d p t) ≤ L)
    (hx : x ∈ Ioo L (P-L)) (hc : x ∈ core d p t) : x ∈ middle d p t := by
  have hf := (core_bands d p t).finite
  refine ⟨hc,?_,?_⟩
  · by_contra! h
    have he : Ioo 0 x ⊆ core d p t := by
      rintro y hy
      have hy' : y ∈ Ioo 0 P := ⟨hy.1,hy.2.trans hc.2.2⟩
      refine ⟨(core_iff d p hy').mpr ⟨⟨0,by omega⟩,?_,?_⟩,hy'⟩
      · have ho := d.strict hy.1
        rw [d.clock_zero] at ho
        show p.edge 0 - t < d.clock y
        rw [p.start]
        exact (sub_lt_self _ ht).trans ho
      · show d.clock y < p.edge 0+t
        rw [p.start,zero_add]
        exact (d.strict hy.2).trans_le h
    have hh := (measureReal_mono he hf).trans hl
    rw [Real.volume_real_Ioo,sub_zero,max_eq_left hc.2.1.le] at hh
    exact hx.1.not_ge hh
  · by_contra! h
    have he : Ioo x P ⊆ core d p t := by
      rintro y hy
      have hy' : y ∈ Ioo 0 P := ⟨hc.2.1.trans hy.1,hy.2⟩
      refine ⟨(core_iff d p hy').mpr ⟨⟨N,by omega⟩,?_,?_⟩,hy'⟩
      · show p.edge N - t < d.clock y
        rw [p.stop]
        exact h.trans_lt (d.strict hy.1)
      · show d.clock y < p.edge N+t
        rw [p.stop]
        exact (show d.clock y < d.B from d.strict hy.2).trans (lt_add_of_pos_right _ ht)
    have hh := (measureReal_mono he hf).trans hl
    rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hc.2.2.le)] at hh
    linarith only [hh,hx.2]

end FlatContainers.Plane.Footprint
#print axioms FlatContainers.Plane.Footprint.middle_bands
#print axioms FlatContainers.Plane.Footprint.central
end


/-!
Capture almost all occupied area by a finite union of strips.
The projection intervals come directly from the first cut.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll Roll.Deck Cylinder
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {P t E V : ℝ} {N j : ℕ} (c : Deck)

lemma off_cut (hu : UnitArea (c.slit U 0)) (d : c.WidthOf U)
    (p : Partition d.B N) (t : ℝ) :
    lost (c.slit U 0) (core d p t) = mass (d.family hu).occupied p.δ t := by
  let A := {s | t ≤ p.δ s}
  have hh : c.slit U 0 \ Prod.fst ⁻¹' core d p t = c.slit U 0 ∩ d.chart ⁻¹' A := by
    ext z
    by_cases hz : z ∈ c.slit U 0
    · have h : z.1 ∈ Ioo 0 c.P := by simpa [strip] using hz.2
      have he : d.chart z = d.clock z.1 := by
        change d.clock (phase c.pos z.1) = _
        rw [phase_fixed c.pos (Ioo_subset_Ioc_self h)]
      simp only [Set.mem_sdiff,mem_preimage,mem_inter_iff,hz,true_and,he,core,h,and_true,
        A,mem_ofPred_eq,not_lt]
    · simp [hz]
  rw [lost,hh]
  exact d.occupied hu (show MeasurableSet A from
    measurableSet_le measurable_const p.continuous.measurable)

def margin (V E : ℝ) := Real.sqrt V*Real.sqrt (Family.Aperture.rate*E)

def allowance (k : ℕ) := Family.Aperture.improved*(12*k)

lemma allowance_lt {k : ℕ} (hk : 0 < k) : allowance k < 5*k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  unfold allowance
  linarith only [mul_lt_mul_of_pos_right Family.Aperture.improved_lt hp]

theorem one {X : Region} (ho : c.Opened U) (hu : UnitArea (c.slit U 0)) (ha : c.Across U)
    (hE : 18 ≤ E) (hp : Family.Aperture.rate*E < c.P^2)
    (hi : X ⊆ c.slit U 0) (hm : X ⊆ strip (Real.sqrt (Family.Aperture.rate*E))
      (c.P-Real.sqrt (Family.Aperture.rate*E))) :
    ∃ H, Bands (arcs E-1) H ∧ volume.real H ≤ Real.sqrt (allowance (arcs E-1)) ∧
      ∀ j, 1 ≤ j → c.eigen U j ≤ E →
        Aperture.best j ≤ (1-lost X H/100)*c.eigen U j := by
  obtain ⟨d⟩ := c.width_exists ho ha
  have hb : 1 ≤ arcs (max E 18) ∧ (arcs (max E 18):ℝ) ≤ E/8 := by
    rw [max_eq_left hE]
    exact ⟨(arc_bounds hE).1,(arc_bounds hE).2.2⟩
  obtain ⟨p,hp'⟩ := (d.family hu).quantiles hb.1
  obtain ⟨t,ht,hs⟩ := Family.Aperture.earliest (d.family hu) p hb.2
    (by rwa [d.period hu])
  have hs₀ := Family.Aperture.restricted_bound (d.family hu) p
    (Family.Aperture.before_meas (d.family hu) p t) hs hb.2
  have hw : ((arcs (max E 18)-1:ℕ):ℝ) ≤ 12*((arcs E-1:ℕ):ℝ)/12 := by
    rw [max_eq_left hE]
    linarith
  have hs₁ := Family.Aperture.internal (d.family hu) p hw ht.positive hs
  obtain ⟨b,hb,hz⟩ := find_seam d p hu ht
  have h : Bands (arcs E-1) (middle d p t) := by
    have h' : arcs (max E 18)-1 = arcs E-1 := by rw [max_eq_left hE]
    exact h' ▸ middle_bands d p t
  have hl : lost X (middle d p t) ≤ lost (c.slit U 0) (core d p t) := by
    refine measureReal_mono ?_ (measure_ne_top_of_subset sdiff_subset hu.finite)
    rintro z ⟨hz,hz'⟩
    exact ⟨hi hz,fun hz'' => hz' (central d p ht.positive (core_length d p hs₀) (hm hz) hz'')⟩
  refine ⟨middle d p t,h,middle_length d p hu hs₁,?_⟩
  intro j hj he
  have hv := c.valid (kept_body d p ho hu ht) hb
  have hh := (Aperture.lower hv hj).trans (c.gain_at ho hu d p hp' ht hb hz hj he)
  rw [kept_area d p ho hu t hb,sub_sub_cancel] at hh
  rw [off_cut c hu d p] at hl
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hl]) ((c.compact ho).nonneg _))

theorem scaled {X : Region} (ho : c.Opened U) (hv : area (c.slit U 0) = V) (ha : c.Across U)
    (hE : 18 ≤ E) (hp : V*Family.Aperture.rate*E < c.P^2)
    (hi : X ⊆ c.slit U 0) (hm : X ⊆ strip (margin V E) (c.P-margin V E)) :
    ∃ H, Bands (arcs E-1) H ∧
      volume.real H ≤ Real.sqrt V*Real.sqrt (allowance (arcs E-1)) ∧
      ∀ j, 1 ≤ j → V*c.eigen U j ≤ E →
        Aperture.best j ≤ (V-lost X H/100)*c.eigen U j := by
  let t := Real.sqrt V
  have hv' : 0 < V := hv ▸ ho.base.pos
  have ht := Real.sqrt_pos.mpr hv'
  have ht' : t^2 = V := Real.sq_sqrt hv'.le
  let D := c.stretch (inv_pos.mpr ht)
  let W := t⁻¹ • U
  have hw : D.Opened W := c.stretch_open (inv_pos.mpr ht) ho
  have hu : UnitArea (D.slit W 0) := by
    refine ⟨hw.base,?_⟩
    unfold D W
    rw [c.slit_scale,area_scale (inv_pos.mpr ht),hv,inv_pow,ht',inv_mul_cancel₀ hv'.ne']
  have h₀ : Family.Aperture.rate*E < D.P^2 := by
    change _ < (t⁻¹*c.P)^2
    rw [mul_pow,inv_pow,lt_inv_mul_iff₀ (sq_pos_of_pos ht),ht',← mul_assoc]
    exact hp
  have hx : t⁻¹ • X ⊆ D.slit W 0 := by
    unfold D W
    rw [c.slit_scale]
    exact smul_set_mono hi
  have hm' : t⁻¹ • X ⊆ strip (Real.sqrt (Family.Aperture.rate*E))
      (D.P-Real.sqrt (Family.Aperture.rate*E)) := by
    rintro _ ⟨z,hz,rfl⟩
    change t⁻¹*z.1 ∈ Ioo _ (t⁻¹*c.P-_)
    refine ⟨(lt_inv_mul_iff₀ ht).mpr (hm hz).1,?_⟩
    rw [lt_sub_iff_add_lt,lt_inv_mul_iff₀ ht,mul_add,mul_inv_cancel_left₀ ht.ne']
    exact lt_sub_iff_add_lt.mp (hm hz).2
  obtain ⟨H,hh,hl,hb⟩ := one D hw hu (c.stretch_across (inv_pos.mpr ht) ha) hE h₀ hx hm'
  refine ⟨t • H,hh.dilate ht,?_,?_⟩
  · rw [length_scale ht]
    exact mul_le_mul_of_nonneg_left hl ht.le
  intro j hj he
  have h₁ : D.eigen W j ≤ V*c.eigen U j := by
    have hz := c.scale (inv_pos.mpr ht) ho j
    rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos ht),ht'] at hz
    exact hz
  have h' := hb j hj (h₁.trans he)
  have hc : 0 < 1-lost (t⁻¹ • X) H/100 :=
    pos_of_mul_pos_left ((Aperture.positive hj).trans_le h') ((D.compact hw).nonneg _)
  have hs : lost X (t • H) = V*lost (t⁻¹ • X) H := by
    have h := lost_scale ht (t⁻¹ • X) H
    rwa [smul_inv_smul₀ ht.ne',ht'] at h
  refine h'.trans ((mul_le_mul_of_nonneg_left h₁ hc.le).trans ?_)
  rw [hs]
  exact le_of_eq (by ring)

end FlatContainers.Plane.Footprint
#print axioms FlatContainers.Plane.Footprint.one
#print axioms FlatContainers.Plane.Footprint.scaled
end


/-!
Insert a bounded competitor into a cylinder of arbitrarily long
period. Allow a small area surplus for an auxiliary horizontal band.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll Roll.Deck
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {P t E V L : ℝ} {N j : ℕ}

lemma margin_eq (hv : 0 ≤ V) : margin V E = Real.sqrt (V*Family.Aperture.rate*E) := by
  rw [margin,← Real.sqrt_mul hv,mul_assoc]

lemma margin_le {v : ℝ} (h : v ≤ V) : margin v E ≤ margin V E :=
  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)

theorem square_bound (hu : Body U) (hs : U ⊆ square L)
    (hv : area U < V) (hE : 18 ≤ E) (hm : ∀ z ∈ U, margin V E < z.1) :
    ∃ H, Bands (arcs E-1) H ∧ volume.real H ≤ Real.sqrt V*Real.sqrt (allowance (arcs E-1)) ∧
      ∀ j, 1 ≤ j → V*Dirichlet.eigen U j ≤ E →
        Aperture.best j ≤ (V-lost U H/100)*Dirichlet.eigen U j := by
  have hv' := hu.pos.trans hv
  let P := max L 0 + margin V E + 1
  have hm' : 0 ≤ margin V E := by unfold margin; positivity
  have hp : Real.sqrt (V*Family.Aperture.rate*E) < P := by
    rw [← margin_eq hv'.le]
    unfold P
    linarith only [le_max_right L 0]
  let c : Deck := ⟨P,(Real.sqrt_nonneg _).trans_lt hp,1,norm_one⟩
  have hE' : 0 < E := lt_of_lt_of_le (by norm_num) hE
  have hp' : V*Family.Aperture.rate*E < c.P^2 :=
    lt_of_le_of_lt (Real.sq_sqrt (mul_nonneg (mul_nonneg hv'.le Family.Aperture.rate_pos.le) hE'.le)).symm.le
      (pow_lt_pow_left₀ hp (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0))
  have hl : L+margin V E ≤ c.P := by
    show L+margin V E ≤ max L 0 + margin V E + 1
    linarith only [le_max_left L 0]
  obtain ⟨ho,hh,hj⟩ := c.embed hu hs ((le_add_of_nonneg_right hm').trans hl)
  obtain ⟨W,hw,hi,ha,ha'⟩ := c.add_band ho (by rwa [hh])
  have he : U ⊆ c.slit W 0 := by
    rw [← hh]
    exact inter_subset_inter hi Subset.rfl
  have h₀ : area (c.slit W 0)*Family.Aperture.rate*E < c.P^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha Family.Aperture.rate_pos.le)
        (by linarith only [hE])) hp'
  have hm₀ : U ⊆ strip (margin (area (c.slit W 0)) E) (c.P-margin (area (c.slit W 0)) E) := by
    intro z hz
    refine ⟨(margin_le ha).trans_lt (hm z hz),lt_sub_iff_add_lt.mpr ?_⟩
    exact (add_lt_add_of_lt_of_le (hs hz).1.2 (margin_le ha)).trans_le hl
  obtain ⟨H,h,hl,hcost⟩ := scaled c hw rfl ha' hE h₀ he hm₀
  refine ⟨H,h,hl.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha)
    (Real.sqrt_nonneg _)),?_⟩
  intro j hj' hcap
  have h₁ := (c.antitone ho hi j).trans (hj j)
  have he' : area (c.slit W 0)*c.eigen W j ≤ E :=
    (mul_le_mul ha h₁ ((c.compact hw).nonneg _) (hu.pos.trans hv).le).trans hcap
  have h₂ := hcost j hj' he'
  have hc : 0 < area (c.slit W 0)-lost U H/100 :=
    pos_of_mul_pos_left ((Aperture.positive hj').trans_le h₂) ((c.compact hw).nonneg _)
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ hc.le).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith only [ha])
    (Dirichlet.nonneg hu _)

lemma move_box (U : Region) (h : Bornology.IsBounded U) (a : ℝ) (ha : 0 ≤ a) :
    ∃ x : Point, ∃ L, x +ᵥ U ⊆ square L ∧ ∀ z ∈ x +ᵥ U, a < z.1 := by
  obtain ⟨r,hr⟩ := h.subset_ball (0:Point)
  have he (z : Point) (hz : z ∈ U) :
      (-r < z.1 ∧ z.1 < r) ∧ -r < z.2 ∧ z.2 < r := by
    have h' := hr hz
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at h'
    simpa only [Prod.fst_zero,Prod.snd_zero,sub_zero,abs_lt] using h'
  refine ⟨(r+a,r+a),2*r+a,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have h' := he z hz
    change r+a+z.1 ∈ Ioo 0 (2*r+a) ∧ r+a+z.2 ∈ Ioo 0 (2*r+a)
    exact ⟨⟨by linarith only [ha,h'.1.1],by linarith only [h'.1.2]⟩,
      ⟨by linarith only [ha,h'.2.1],by linarith only [h'.2.2]⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    change a < r+a+z.1
    linarith only [(he z hz).1.1]

theorem bounded (hu : Body U) (hb : Bornology.IsBounded U)
    (hv : area U < V) (hE : 18 ≤ E) :
    ∃ H, Bands (arcs E-1) H ∧ volume.real H ≤ Real.sqrt V*Real.sqrt (allowance (arcs E-1)) ∧
      ∀ j, 1 ≤ j → V*Dirichlet.eigen U j ≤ E →
        Aperture.best j ≤ (V-lost U H/100)*Dirichlet.eigen U j := by
  obtain ⟨z,L,h,hm⟩ := move_box U hb (margin V E) (by unfold margin; positivity)
  obtain ⟨H,hh,hl,hc⟩ := square_bound (hu.translate z) h (by rwa [area_translate]) hE hm
  refine ⟨(-z.1) +ᵥ H,hh.shift _,by rwa [length_shift],?_⟩
  intro j hj he
  have hi := hc j hj (by rwa [Dirichlet.translate hu])
  rw [Dirichlet.translate hu] at hi
  have hs : lost U ((-z.1) +ᵥ H) = lost (z +ᵥ U) H := by
    have hh := lost_shift z U ((-z.1) +ᵥ H)
    rw [vadd_neg_vadd] at hh
    exact hh.symm
  rwa [hs]

end FlatContainers.Plane.Footprint
#print axioms FlatContainers.Plane.Footprint.bounded
