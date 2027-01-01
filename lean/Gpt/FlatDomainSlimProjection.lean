import Gpt.FlatDomainBandPlanar

/-!
A gap removal map for open one-dimensional sets of finite length.
The map is a translation in a neighborhood of each point of the set.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

variable {A : Set ℝ} {a b x y : ℝ}

def scan (A : Set ℝ) (x : ℝ) := volume.real (A ∩ Iic x)

lemma scan_split (ho : IsOpen A) (hf : volume A ≠ ⊤) (h : x ≤ y) :
    scan A y = scan A x + volume.real (A ∩ Ioc x y) := by
  have he : A ∩ Iic y = (A ∩ Iic x) ∪ (A ∩ Ioc x y) := by
    ext z
    constructor
    · rintro ⟨hz,hy⟩
      rcases le_or_gt z x with hx|hx
      · exact Or.inl ⟨hz,hx⟩
      · exact Or.inr ⟨hz,hx,hy⟩
    · rintro (⟨hz,hx⟩ | ⟨hz,_,hy⟩)
      · exact ⟨hz,le_trans hx h⟩
      · exact ⟨hz,hy⟩
  have hd : Disjoint (A ∩ Iic x) (A ∩ Ioc x y) :=
    disjoint_left.mpr fun _ hz hw => hw.2.1.not_ge hz.2
  rw [scan,he]
  exact measureReal_union hd (ho.measurableSet.inter measurableSet_Ioc)
    (measure_ne_top_of_subset inter_subset_left hf)
    (measure_ne_top_of_subset inter_subset_left hf)

lemma scan_interval (ho : IsOpen A) (hf : volume A ≠ ⊤) (h : x ≤ y) (hi : Ioc x y ⊆ A) :
    scan A y - y = scan A x - x := by
  rw [scan_split ho hf h,inter_eq_self_of_subset_right hi,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h)]
  ring

lemma scan_local (ho : IsOpen A) (hf : volume A ≠ ⊤) (hx : x ∈ A) :
    ∀ᶠ y in 𝓝 x, scan A y - y = scan A x - x := by
  obtain ⟨a,b,⟨h₁,h₂⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
  rcases le_total x y with h|h
  · exact scan_interval ho hf h (fun _ hz => hi ⟨h₁.trans hz.1,hz.2.trans_lt hy.2⟩)
  · exact (scan_interval ho hf h (fun _ hz => hi ⟨hy.1.trans hz.1,hz.2.trans_lt h₂⟩)).symm

lemma scan_strict (ho : IsOpen A) (hf : volume A ≠ ⊤) : StrictMonoOn (scan A) A := by
  intro x hx y _ h
  obtain ⟨a,b,⟨h₁,h₂⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  rw [scan_split ho hf h.le]
  have hs : Ioo x (min y b) ⊆ A ∩ Ioc x y := by
    rintro z ⟨hz,hz'⟩
    exact ⟨hi ⟨h₁.trans hz,hz'.trans_le (min_le_right _ _)⟩,hz,
      hz'.le.trans (min_le_left _ _)⟩
  have hp := isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (lt_min h h₂))
  exact lt_add_of_pos_right _ (ENNReal.toReal_pos (hp.trans_le (measure_mono hs)).ne'
    (measure_ne_top_of_subset inter_subset_left hf))

lemma scan_mem (ho : IsOpen A) (hf : volume A ≠ ⊤) (hx : x ∈ A) :
    scan A x ∈ Ioo 0 (volume.real A) := by
  obtain ⟨a,b,⟨h₁,h₂⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  obtain ⟨z,hz,hz'⟩ := exists_between h₁
  obtain ⟨w,hw,hw'⟩ := exists_between h₂
  exact ⟨measureReal_nonneg.trans_lt (scan_strict ho hf (hi ⟨hz,hz'.trans h₂⟩) hx hz'),
    (scan_strict ho hf hx (hi ⟨h₁.trans hw,hw'⟩) hw).trans_le
      (measureReal_mono inter_subset_left hf)⟩

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.scan_local
#print axioms FlatContainers.Plane.Slim.scan_strict
end


/-!
Pack every open set by translating the separated horizontal pieces.
Neither vertical coordinates nor any inclusive eigenvalue count change.
The labels of distinct nonempty pieces form a countable set.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {P : ℝ}

def shadow (U : Region) := Prod.fst '' U

theorem shrink (hu : Body U) (hf : volume (shadow U) ≠ ⊤)
    (hp : volume.real (shadow U) ≤ P) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Thin Y false P ∧
      (∀ b, Thin U true b → Thin Y true b) ∧
      ∀ i, 1 ≤ i → eigen Y i = eigen U i := by
  let A := shadow U
  have ho : IsOpen A := isOpenMap_fst U hu.opens
  let r := fun z : Point => scan A z.1 - z.1
  let ι := r '' U
  let f := fun i : ι => U ∩ {z | r z = i.val}
  let v := fun i : ι => (i.val,(0:ℝ))
  let g := fun i : ι => v i +ᵥ f i
  have hf₁ (i : ι) : (f i).Nonempty := by
    obtain ⟨z,hz,he⟩ := i.property
    exact ⟨z,hz,he⟩
  have hf₂ (i : ι) : IsOpen (f i) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨hz,he⟩
    have hh := (continuous_fst.tendsto z).eventually
      (scan_local ho hf (show z.1 ∈ A from mem_image_of_mem _ hz))
    filter_upwards [hu.opens.mem_nhds hz,hh] with w hw hw'
    exact ⟨hw,hw'.trans he⟩
  have hf₃ : Pairwise (fun i j => Disjoint (f i) (f j)) :=
    fun _ _ h => disjoint_left.mpr fun _ hz hw =>
      h (Subtype.ext ((show r _ = _ from hz.2).symm.trans hw.2))
  have hι : Countable ι := hf₃.countable_of_isOpen_disjoint hf₂ hf₁
  have hg (i : ι) (z : Point) (hz : z ∈ f i) :
      (v i +ᵥ z).1 = scan A z.1 := by
    change i.val + z.1 = _
    rw [← show r z = i.val from hz.2]
    exact sub_add_cancel _ _
  have hg₂ (i : ι) : IsOpen (g i) := (hf₂ i).vadd _
  have hg₃ : Pairwise (fun i j => Disjoint (g i) (g j)) := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have he' : scan A w.1 = scan A z.1 :=
      (hg _ _ hw).symm.trans ((congrArg Prod.fst he).trans (hg _ _ hz))
    have h' := (scan_strict ho hf).injOn (mem_image_of_mem _ hw.1)
      (mem_image_of_mem _ hz.1) he'
    apply h
    apply Subtype.ext
    rw [← show r z = i.val from hz.2,← show r w = j.val from hw.2]
    unfold r
    rw [h']
  have he : ⋃ i, f i = U := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    exact fun z hz => mem_iUnion.mpr ⟨⟨r z,mem_image_of_mem _ hz⟩,hz,rfl⟩
  let Y := ⋃ i, g i
  have hvol : volume Y = volume U := by
    unfold Y
    rw [measure_iUnion hg₃ (fun i => (hg₂ i).measurableSet),← he,
      measure_iUnion hf₃ (fun i => (hf₂ i).measurableSet)]
    exact tsum_congr fun i => measure_vadd _ _ _
  have hy : Body Y := by
    obtain ⟨z,hz⟩ := hu.inhabited
    let i : ι := ⟨r z,mem_image_of_mem _ hz⟩
    exact ⟨⟨isOpen_iUnion hg₂,hvol.trans_ne hu.finite⟩,
      ⟨v i +ᵥ z,mem_iUnion.mpr ⟨i,z,⟨hz,rfl⟩,rfl⟩⟩⟩
  have hc (t : ℝ) : S.count Y t = S.count U t := by
    have hc₁ := union_count f (by rw [he]; exact hu.toRegular) hf₂ hf₃ t
    rw [he] at hc₁
    exact (union_count g hy.toRegular hg₂ hg₃ t).trans
      ((tsum_congr fun i => shift (hu.toRegular.subset inter_subset_left (hf₂ i)) (v i) t).trans hc₁.symm)
  refine ⟨Y,hy,congrArg ENNReal.toReal hvol,⟨0,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    change 0 < (v i +ᵥ z).1 ∧ (v i +ᵥ z).1 < 0+P
    rw [hg i z hz,zero_add]
    exact Ioo_subset_Ioo le_rfl hp (scan_mem ho hf (mem_image_of_mem _ hz.1))
  · rintro b ⟨l,hl⟩
    refine ⟨l,fun x hx => ?_⟩
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    change l < 0+z.2 ∧ 0+z.2 < l+b
    rw [zero_add]
    exact hl z hz.1
  · intro i hi
    change S.value Y i = S.value U i
    apply le_antisymm
    · rw [← S.counts hy hi,hc,S.counts hu hi]
    · rw [← S.counts hu hi,← hc,S.counts hy hi]

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.shrink
end


/-!
If the shadow has length greater than P, no measurable set of
length at most P captures all but arbitrarily little of the area.
The proof uses finitely many local open rectangles in the domain.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Metric Cylinder
open scoped ENNReal Topology Pointwise

variable {U : Region} {P : ℝ} {K : Set ℝ}

lemma rectangle_floor (hu : Body U) (hi : K ⊆ shadow U) (hk : IsCompact K)
    (hn : K.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ K, ENNReal.ofReal r ≤ width U false t := by
  have hl (x : ℝ) : ∃ r : ℝ, 0 < r ∧
      (x ∈ K → ∀ᶠ t in 𝓝 x, ENNReal.ofReal r ≤ width U false t) := by
    by_cases h : x ∈ K
    · obtain ⟨⟨x,y⟩,hy,rfl⟩ := hi h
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
  obtain ⟨s,_,hs⟩ := hk.elim_nhds_subcover W hh
  obtain ⟨y,hy⟩ := hn
  obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hs hy)
  obtain ⟨a,_,ht⟩ := s.exists_min_image r ⟨z,hz⟩
  refine ⟨r a,hr a,fun z hz => ?_⟩
  obtain ⟨w,hw,h'⟩ := mem_iUnion₂.mp (hs hz)
  exact (ENNReal.ofReal_le_ofReal (ht w hw)).trans h'

theorem missed (hu : Body U) (hp' : 0 ≤ P) (hp : ENNReal.ofReal P < volume (shadow U)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : Set ℝ, MeasurableSet H → volume H ≠ ⊤ →
      volume.real H ≤ P → δ ≤ Footprint.lost U H := by
  have ho : IsOpen (shadow U) := isOpenMap_fst U hu.opens
  obtain ⟨K,hi,hk,hl⟩ := ho.exists_lt_isCompact hp
  have hK : volume K ≠ ⊤ := hk.measure_lt_top.ne
  have hh : P < volume.real K := (ENNReal.ofReal_lt_iff_lt_toReal hp' hK).mp hl
  have hn : K.Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro he
    rw [he,measure_empty] at hl
    exact hl.not_ge bot_le
  obtain ⟨r,hr,hw⟩ := rectangle_floor hu hi hk hn
  refine ⟨r*(volume.real K-P),mul_pos hr (sub_pos.mpr hh),fun H hH hf he => ?_⟩
  have h₀ : volume.real K - P ≤ volume.real (K \ H) :=
    (sub_le_sub_left he _).trans (le_measureReal_sdiff hf)
  have h₁ : ENNReal.ofReal r * volume (K \ H) ≤ volume (U \ Prod.fst ⁻¹' H) := by
    rw [← setLIntegral_const]
    apply (setLIntegral_mono (μ := volume) (s := K \ H) (f := fun _ => ENNReal.ofReal r) (width_meas hu.opens false) (fun x hx => hw x hx.1)).trans
    rw [← width_cut hu.opens false (hk.measurableSet.diff hH)]
    exact measure_mono (fun _ hx => ⟨hx.1,hx.2.2⟩)
  have h₂ := ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset hu.finite) h₁
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le] at h₂
  exact (mul_le_mul_of_nonneg_left h₀ hr.le).trans h₂

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.missed
