import Gpt.FlatDomainSlimEntry

/-!
For a domain which resists every uniform discount, the projection
bound is exact. There is no need to assume minimization of any
single entry, or to discard a set of small relative area.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y : Region} {P E L R : ℝ} {n : ℕ}

lemma containing (hb : Bornology.IsBounded U) :
    ∃ b, Thin U false b ∧ Thin U true b := by
  obtain ⟨r,hr⟩ := hb.subset_ball (0:Point)
  have he (z : Point) (hz : z ∈ U) :
      (-r < z.1 ∧ z.1 < r) ∧ -r < z.2 ∧ z.2 < r := by
    have h' := hr hz
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at h'
    simpa only [Prod.fst_zero,Prod.snd_zero,sub_zero,abs_lt] using h'
  refine ⟨2*r,⟨-r,fun z hz => ?_⟩,⟨-r,fun z hz => ?_⟩⟩ <;>
    rw [show -r+2*r = r by ring]
  · exact (he z hz).1
  · exact (he z hz).2

lemma finite_shadow (hb : Bornology.IsBounded U) : volume (shadow U) ≠ ⊤ := by
  obtain ⟨b,⟨l,hl⟩,_⟩ := containing hb
  have hh : shadow U ⊆ Ioo l (l+b) := image_subset_iff.mpr (fun z hz => hl z hz)
  exact measure_ne_top_of_subset hh (by finiteness)

lemma shadow_shift (z : Point) (U : Region) :
    volume (shadow (z +ᵥ U)) = volume (shadow U) := by
  have he : shadow (z +ᵥ U) = z.1 +ᵥ shadow U := by
    ext x
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨_,mem_image_of_mem _ hw,rfl⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨_,⟨_,hw,rfl⟩,rfl⟩
  rw [he,measure_vadd]

theorem discount (hu : UnitArea U) (hb : Bornology.IsBounded U) (hn : 1 ≤ n)
    (he : S.value U n < E)
    (hl : Real.sqrt (Footprint.allowance (arcs E - 1)) < volume.real (shadow U)) :
    ∃ Y, UnitArea Y ∧ S.Discount n U Y := by
  obtain ⟨b,hx,hy⟩ := containing hb
  obtain ⟨z,P,hp,hP,hm,hs,_⟩ := place hu.toBody hx hy ((S.positive hu.toBody hn).trans he)
  obtain ⟨L,hL,hL'⟩ := exists_between hl
  have h : ENNReal.ofReal L < volume (shadow (z +ᵥ U)) := by
    rw [shadow_shift]
    exact (ENNReal.ofReal_lt_iff_lt_toReal ((Real.sqrt_nonneg _).trans hL.le)
      (finite_shadow hb)).mpr hL'
  have he' : S.value (z +ᵥ U) n < E := by rwa [S.translate z hu.toBody hn]
  obtain ⟨B,hb,_,_,_,Y,hY,_,hd,hc,_⟩ := reduce_long (hu.translate z) hn he'
    hp hP hm hs hL one_pos (by norm_num : (1:ℝ) < 2) h
  refine ⟨_,normal_unit hY,1+area B-(1+area B-area Y)/100,
    by linarith only [hb.pos,hY.pos],by linarith only [hd],?_⟩
  intro i hi hin
  rw [S.value_normal hY hi,← S.translate z hu.toBody hi]
  exact hc i hi hin

theorem blocked (hu : UnitArea U) (hb : Bornology.IsBounded U) (hn : 1 ≤ n)
    (he : S.value U n ≤ E) (hblock : ∀ Y, UnitArea Y → S.Discount n U Y → False) :
    volume.real (shadow U) ≤ Real.sqrt (Footprint.allowance (Footprint.quota E)) := by
  let k := Footprint.quota E
  let F : ℝ := 12*((k+1:ℕ):ℝ)
  have h : E < F := by
    have hh : E/12 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold F
    push_cast
    linarith only [hh]
  have hh : arcs F - 1 = k := by
    rw [arcs,show F/12 = ((k+1:ℕ):ℝ) by unfold F; ring,Nat.ceil_natCast]
    omega
  by_contra! h'
  obtain ⟨Y,hY,hc⟩ := discount hu hb hn (he.trans_lt h) (by rwa [hh])
  exact hblock Y hY hc

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.discount
#print axioms FlatContainers.Plane.Slim.blocked
end


/-!
Each connected component uses its own integer quota. Its last
active rank counts the full terminal cluster of that component.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y : Region} {P E L R : ℝ} {n : ℕ}

lemma obstruction (hu : UnitArea U) (hn : 1 ≤ n) (he : S.value U n ≤ E)
    (hconn : IsPreconnected U) (hblock : ∀ Y, UnitArea Y → S.Discount n U Y → False)
    {z w : Point} (hz : z ∈ U) (hw : w ∈ U) :
    chord z w ≤ Real.sqrt (Footprint.allowance (Footprint.quota E)) := by
  by_contra! h
  obtain ⟨a,b,ha,hc⟩ := align ((Real.sqrt_nonneg _).trans_lt h)
  let A := rot a b '' U
  have hh : UnitArea A := hu.rotate ha
  have hv : S.value A n ≤ E := (isotropic a b ha hu n hn).le.trans he
  have hb (Y : Region) (hy : UnitArea Y) (hd : S.Discount n A Y) : False := by
    obtain ⟨t,ht,ht',hc⟩ := hd
    apply hblock Y hy
    refine ⟨t,ht,ht',?_⟩
    intro i hi hin
    rw [← isotropic a b ha hu i hi]
    exact hc i hi hin
  have hi : IsPreconnected A :=
    hconn.image _ (rot a b).continuous_of_finiteDimensional.continuousOn
  have ht : Bornology.IsBounded A := Metric.isBounded_iff.mpr ⟨_,fun x hx y hy =>
    (dist_le x y).trans (Spectrum.width data isotropic hh hi hn hv hb hx hy)⟩
  have hw' : Icc (rot a b w).1 (rot a b z).1 ⊆ shadow A := by
    intro t ht
    obtain ⟨x,hx,hx'⟩ := hi.intermediate_value
      (show rot a b w ∈ A from mem_image_of_mem _ hw)
      (show rot a b z ∈ A from mem_image_of_mem _ hz)
      continuous_fst.continuousOn ht
    exact ⟨x,hx,hx'⟩
  have he' := (measureReal_mono hw' (finite_shadow ht)).trans (blocked hh ht hn hv hb)
  rw [Real.volume_real_Icc,hc] at he'
  exact h.not_ge ((le_max_left _ _).trans he')

theorem chord_bound (hu : Body U) (hn : 1 ≤ n) (hm : Minimal U n)
    (hx : X ∈ components U) {z w : Point} (hz : z ∈ X) (hw : w ∈ X) :
    chord z w ≤ Real.sqrt (area X) *
      Real.sqrt (Footprint.allowance (Footprint.quota (area X*eigen U n))) := by
  have h : S.Minimal n U := hm
  obtain ⟨hd,he⟩ := Component.split (Component.subset hx)
  have hc := Component.connected hx
  have hX := Component.body hu.toRegular hx
  have hY := Component.rest hu.toRegular hx
  let L := S.value U n
  let r := S.count X L
  let c := (Real.sqrt (area X))⁻¹
  have hr : 1 ≤ r := h.active data hu hn hX hY hd he
  have hv : S.value (normal X) r ≤ area X*L := by
    rw [S.value_normal hX hr]
    exact mul_le_mul_of_nonneg_left ((S.counts hX hr).mp le_rfl) hX.pos.le
  have hsm : Continuous (fun z : Point => c • z) := by fun_prop
  have hi : IsPreconnected (normal X) :=
    hc.image (fun z => c • z) hsm.continuousOn
  have hh := obstruction (normal_unit hX) hr hv hi
    (fun _ hy hb => h.block data hu hn hX hY hd he hy hb)
    (show c • z ∈ normal X from ⟨z,hz,rfl⟩)
    (show c • w ∈ normal X from ⟨w,hw,rfl⟩)
  rw [chord_scale (scale_normal hX),← div_eq_inv_mul,div_le_iff₀ (Real.sqrt_pos.mpr hX.pos),
    mul_comm _ (Real.sqrt _)] at hh
  exact hh

theorem component (hu : Body U) (hn : 1 ≤ n) (hm : Minimal U n)
    (hx : X ∈ components U) :
    diameter X ≤ Real.sqrt (area X) *
      Real.sqrt (Footprint.allowance (Footprint.quota (area X*eigen U n))) := by
  obtain ⟨x,hx'⟩ := (Component.body hu.toRegular hx).inhabited
  refine csSup_le ⟨_,x,hx',x,hx',rfl⟩ ?_
  rintro _ ⟨z,hz,w,hw,rfl⟩
  exact chord_bound hu hn hm hx hz hw

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.chord_bound
#print axioms FlatContainers.Plane.Slim.component
end


/-!
Cauchy–Schwarz combines the component bounds. Integer quotas
sum to at most the single quota of the whole open set.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y : Region} {P E L R : ℝ} {n : ℕ}

lemma allowance_nonneg (k : ℕ) : 0 ≤ Footprint.allowance k := by
  have hh := Family.Aperture.cost_pos
  unfold Footprint.allowance Family.Aperture.improved
  positivity

lemma aggregate (F : Finset Region) {v : ℝ} (hs : (∑ X ∈ F, area X) ≤ v)
    (hl : 0 < L) (he : v*L ≤ E) :
    (∑ X ∈ F, Footprint.allowance (Footprint.quota (area X*L))) ≤
      Footprint.allowance (Footprint.quota E) := by
  have hh : (∑ X ∈ F, Footprint.quota (area X*L)) ≤ Footprint.quota E := by
    refine Nat.le_floor ?_
    rw [Nat.cast_sum]
    have ht (X : Region) : (Footprint.quota (area X*L):ℝ) ≤ area X*L/12 :=
      Nat.floor_le (div_nonneg (mul_nonneg measureReal_nonneg hl.le) (by norm_num))
    refine (Finset.sum_le_sum (fun X _ => ht X)).trans ?_
    rw [← Finset.sum_div,← Finset.sum_mul]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hs hl.le).trans he) (by norm_num)
  have hc := Family.Aperture.cost_pos
  unfold Footprint.allowance Family.Aperture.improved
  rw [← Finset.mul_sum,← Finset.mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh)
    (by norm_num)) (by positivity)

def Limit (U : Region) (n : ℕ) (E : ℝ) :=
  ∃ F : Finset Region, (F : Set Region) = components U ∧ F.card ≤ n ∧
    (∑ X ∈ F, diameter X) ≤ Real.sqrt (area U*Footprint.allowance (Footprint.quota E))

theorem size_window (hu : Body U) (hn : 1 ≤ n) (hm : Minimal U n)
    (hw : area U*eigen U n ≤ E) : Limit U n E := by
  classical
  have h : S.Minimal n U := hm
  let F := (h.components_finite hu hn).toFinset
  have he : (F : Set Region) = components U := Set.Finite.coe_toFinset _
  have hf (X : Region) (hx : X ∈ F) : X ∈ components U := by
    rw [← he]; exact hx
  refine ⟨F,he,h.finite_bound hu hn F hf,?_⟩
  have hs := (Component.sums S hu.toRegular F hf hu.toRegular Subset.rfl
    (fun X hx => Component.subset (hf X hx)) 0).2
  have hl : 0 < eigen U n := S.positive hu hn
  have hh := aggregate F hs hl hw
  refine (Finset.sum_le_sum (fun X hx => component hu hn hm (hf X hx))).trans ?_
  rw [Real.sqrt_mul hu.pos.le]
  refine (Real.sum_sqrt_mul_sqrt_le F (f := area)
    (g := fun X => Footprint.allowance (Footprint.quota (area X*eigen U n)))
    (fun _ => measureReal_nonneg) (fun _ => allowance_nonneg _)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt hs) (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

theorem size (hu : Body U) (hn : 1 ≤ n) (hm : Minimal U n) :
    Limit U n (TwoShapes.high n) := by
  apply size_window hu hn hm
  by_contra! h
  obtain ⟨X,hx,ha,_,he⟩ := TwoShapes.cheaper hu hn h
  exact hm X hx ha he

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.aggregate
#print axioms FlatContainers.Plane.Slim.size_window
#print axioms FlatContainers.Plane.Slim.size
end


/-!
For a strictly unimprovable vector both coordinates can be packed
by translations of separated pieces and a single quarter turn.
The whole Dirichlet spectrum is preserved, including all higher
entries. The sharp endpoint of the interior estimate is allowed.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y : Region} {P E L R : ℝ} {n : ℕ}

lemma transfer (hm : Minimal U n) (ha : area X = area U)
    (hc : S.LE n X U) : Minimal X n := by
  intro Y hy hv he
  exact hm Y hy (hv.trans ha) (fun i hi hin => (he i hi hin).trans_le (hc i hi hin))

theorem minimal_shadow (hu : UnitArea U) (hn : 1 ≤ n) (hm : Minimal U n)
    (he : S.value U n ≤ E) :
    volume.real (shadow U) ≤ Real.sqrt (Footprint.allowance (Footprint.quota E)) := by
  apply blocked hu (bounded hu.toBody hn hm) hn he
  rintro Y hy ⟨_,_,hb,hc⟩
  apply hm Y hy.toBody (hy.unit.trans hu.unit.symm)
  exact fun i hi hin => (hc i hi hin).trans_lt (mul_lt_of_lt_one_left (S.positive hu.toBody hi) hb)

theorem at_unit (hu : UnitArea U) (hn : 1 ≤ n) (hm : Minimal U n)
    (he : S.value U n ≤ E) :
    ∃ Y, UnitArea Y ∧ Y ⊆ square (Real.sqrt (Footprint.allowance (Footprint.quota E))) ∧
      ∀ i, 1 ≤ i → eigen Y i = eigen U i := by
  obtain ⟨X,hx,ha,hl,_,hc⟩ := shrink hu.toBody (finite_shadow (bounded hu.toBody hn hm))
    (minimal_shadow hu hn hm he)
  have hx' : UnitArea X := ⟨hx,ha.trans hu.unit⟩
  have ht : (0:ℝ)^2+1^2 = 1 := by norm_num
  have hr := hx'.rotate ht
  have hv (i : ℕ) (hi : 1 ≤ i) : S.value (rot 0 1 '' X) i = S.value U i :=
    (isotropic 0 1 ht hx' i hi).trans (hc i hi)
  have hm' := transfer hm (hr.unit.trans hu.unit.symm)
    (fun i hi _ => (hv i hi).le)
  have hh := finite_shadow (bounded hr.toBody hn hm')
  obtain ⟨Y,hy,ha',h₁,h₂,hc'⟩ :=
    shrink hr.toBody hh (minimal_shadow hr hn hm' ((hv n hn).le.trans he))
  have hmX := transfer hm ha (fun i hi _ => (hc i hi).le)
  obtain ⟨b,_,h⟩ := containing (bounded hx hn hmX)
  obtain ⟨z,hz⟩ := fit h₁ (h₂ _ (turn hl h).2)
  have hy' : UnitArea Y := ⟨hy,ha'.trans hr.unit⟩
  exact ⟨_,hy'.translate z,hz,fun i hi =>
    (S.translate z hy hi).trans ((hc' i hi).trans (hv i hi))⟩

theorem repack (hu : Body U) (hn : 1 ≤ n) (hm : Minimal U n)
    (he : area U*eigen U n ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧
      Y ⊆ square (Real.sqrt (area U*Footprint.allowance (Footprint.quota E))) ∧
      ∀ i, 1 ≤ i → eigen Y i = eigen U i := by
  let t := Real.sqrt (area U)
  have ht : 0 < t := Real.sqrt_pos.mpr hu.pos
  have hh : t^2 = area U := Real.sq_sqrt hu.pos.le
  have hnorm := normal_unit hu
  have ha (V : Region) (hv : area V = 1) : area (t • V) = area U := by
    rw [area_scale ht,hv,mul_one,hh]
  have hm' : Minimal (normal U) n := by
    intro V hv hV he
    apply hm _ (hv.scale ht) (ha V (hV.trans hnorm.unit))
    intro i hi hin
    change S.value (t • V) i < S.value U i
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    rw [S.scale hv ht hi,hh,← S.value_normal hu hi]
    exact he i hi hin
  obtain ⟨X,hx,hb,hc⟩ := at_unit hnorm hn hm' ((S.value_normal hu hn).le.trans he)
  rw [Real.sqrt_mul hu.pos.le]
  refine ⟨_,hx.toBody.scale ht,ha X hx.unit,scale_square hb ht,?_⟩
  intro i hi
  change S.value (t • X) i = S.value U i
  apply mul_left_cancel₀ (sq_pos_of_pos ht).ne'
  rw [S.scale hx.toBody ht hi,hh,← S.value_normal hu hi]
  exact hc i hi

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.minimal_shadow
#print axioms FlatContainers.Plane.Slim.repack
