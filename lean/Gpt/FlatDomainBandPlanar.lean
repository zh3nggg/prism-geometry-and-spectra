import Gpt.FlatDomainBandBounded
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences

/-!
Interval lists need not have bounded centers. Extract endpoints in
the compact extended line. A finite length budget excludes every
nonempty ray and allows empty limiting intervals.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll
open scoped ENNReal NNReal Topology Pointwise

variable {N : ℕ} {a b : EReal} {x : ℝ} {H : Set ℝ}

abbrev Marks (N : ℕ) := Fin N → EReal × EReal

def part (a b : EReal) := ((↑) : ℝ → EReal) ⁻¹' Ioo a b

def draw (u : Marks N) := ⋃ i, part (u i).1 (u i).2

lemma draw_open (u : Marks N) : IsOpen (draw u) :=
  isOpen_iUnion fun _ => isOpen_Ioo.preimage continuous_coe_real_ereal

lemma Bands.encode (h : Bands N H) : ∃ u : Marks N, draw u = H := by
  obtain ⟨l,r,rfl⟩ := h
  refine ⟨fun i => (l i,r i),iUnion_congr fun i => ?_⟩
  ext x
  simp [part]

lemma interval_of_finite (hf : volume (part a b) ≠ ⊤) : ∃ l r, part a b = Ioo l r := by
  rcases (part a b).eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨0,0,by simp [h]⟩
  have ha : a ≠ ⊥ := by
    intro he
    have hh : Iio x ⊆ part a b := fun y hy =>
      ⟨he ▸ EReal.bot_lt_coe _,(EReal.coe_lt_coe hy).trans hx.2⟩
    exact (measure_ne_top_of_subset hh hf) Real.volume_Iio
  have hb : b ≠ ⊤ := by
    intro he
    have hh : Ioi x ⊆ part a b := fun y hy =>
      ⟨hx.1.trans (EReal.coe_lt_coe hy),he ▸ EReal.coe_lt_top _⟩
    exact (measure_ne_top_of_subset hh hf) Real.volume_Ioi
  refine ⟨a.toReal,b.toReal,?_⟩
  have ha' := EReal.coe_toReal (ne_of_lt (hx.1.trans (EReal.coe_lt_top _))) ha
  have hb' := EReal.coe_toReal hb (ne_of_gt ((EReal.bot_lt_coe _).trans hx.2))
  ext y
  change (a < (y:EReal) ∧ (y:EReal) < b) ↔ _
  rw [← ha',← hb']
  simp

lemma decode {u : Marks N} (hf : volume (draw u) ≠ ⊤) : Bands N (draw u) := by
  have h (i : Fin N) : ∃ l r, part (u i).1 (u i).2 = Ioo l r :=
    interval_of_finite (measure_ne_top_of_subset (subset_iUnion (fun j => part (u j).1 (u j).2) i) hf)
  choose l r he using h
  exact ⟨l,r,iUnion_congr he⟩

lemma draw_limit {u : Marks N} {f : ℕ → Marks N} (h : Tendsto f atTop (𝓝 u))
    (hx : ∀ i, (x:EReal) ≠ (u i).1 ∧ (x:EReal) ≠ (u i).2) :
    ∀ᶠ m in atTop, x ∈ draw (f m) ↔ x ∈ draw u := by
  have hh (i : Fin N) : ∀ᶠ m in atTop,
      x ∈ part (f m i).1 (f m i).2 ↔ x ∈ part (u i).1 (u i).2 := by
    have ht := tendsto_pi_nhds.mp h i
    have hl : ∀ᶠ m in atTop, (f m i).1 < x ↔ (u i).1 < x := by
      rcases lt_or_gt_of_ne (hx i).1 with h|h
      · exact (ht.fst_nhds.eventually (lt_mem_nhds h)).mono fun _ hm => iff_of_false hm.not_gt h.not_gt
      · exact (ht.fst_nhds.eventually (gt_mem_nhds h)).mono fun _ hm => iff_of_true hm h
    have hr : ∀ᶠ m in atTop, (x:EReal) < (f m i).2 ↔ (x:EReal) < (u i).2 := by
      rcases lt_or_gt_of_ne (hx i).2 with h|h
      · exact (ht.snd_nhds.eventually (lt_mem_nhds h)).mono fun _ hm => iff_of_true hm h
      · exact (ht.snd_nhds.eventually (gt_mem_nhds h)).mono fun _ hm => iff_of_false hm.not_gt h.not_gt
    exact (hl.and hr).mono fun _ hm => and_congr hm.1 hm.2
  filter_upwards [eventually_all.mpr hh] with k hk
  simp only [draw,mem_iUnion,hk]

lemma avoid {x : ℝ} {a : EReal} (hx : x ≠ a.toReal) : (x:EReal) ≠ a := by
  rintro rfl
  exact hx (EReal.toReal_coe _).symm

lemma draw_ae {u : Marks N} {f : ℕ → Marks N} (h : Tendsto f atTop (𝓝 u)) :
    ∀ᵐ x ∂volume, ∀ᶠ m in atTop, x ∈ draw (f m) ↔ x ∈ draw u := by
  have hh (i : Fin N) : ∀ᵐ x : ℝ ∂volume,
      (x:EReal) ≠ (u i).1 ∧ (x:EReal) ≠ (u i).2 :=
    ((volume.ae_ne _).and (volume.ae_ne _)).mono fun _ h => ⟨avoid h.1,avoid h.2⟩
  exact (ae_all_iff.mpr hh).mono fun _ => draw_limit h

lemma draw_fst {u : Marks N} {f : ℕ → Marks N} (h : Tendsto f atTop (𝓝 u)) :
    ∀ᵐ z : Point ∂volume, ∀ᶠ m in atTop, z.1 ∈ draw (f m) ↔ z.1 ∈ draw u :=
  Measure.quasiMeasurePreserving_fst.ae (draw_ae h)

end FlatContainers.Plane.Footprint
end


/-!
Lengths can only decrease in the endpoint limit, while omitted
volume converges by dominated convergence on the initial domain.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll
open scoped ENNReal NNReal Topology Pointwise

variable {N : ℕ} {u : Marks N} {f : ℕ → Marks N} {l : ℕ → ℝ} {L : ℝ}
    {U : Region} {W : ℕ → Region}

lemma trim {B : Set ℝ} (hb : MeasurableSet B) (hf : volume B ≠ ⊤)
    (h : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun m => volume (draw (f m) ∩ B)) atTop (𝓝 (volume (draw u ∩ B))) := by
  refine tendsto_measure_of_ae_tendsto_indicator atTop ((draw_open u).measurableSet.inter hb)
    (fun m => (draw_open (f m)).measurableSet.inter hb) hb hf
    (Eventually.of_forall fun _ => inter_subset_right) ?_
  filter_upwards [draw_ae h] with x hx
  exact hx.mono fun _ hm => and_congr_left' hm

lemma length_limit (h : Tendsto f atTop (𝓝 u))
    (hl : Tendsto l atTop (𝓝 L)) (hb : ∀ m, volume (draw (f m)) ≤ ENNReal.ofReal (l m)) :
    volume (draw u) ≤ ENNReal.ofReal L := by
  let V := fun m : ℕ => draw u ∩ Metric.closedBall (0:ℝ) (m:ℝ)
  have he : ⋃ m, V m = draw u := Metric.iUnion_inter_closedBall_nat _ _
  have hm : Monotone V := fun _ _ h =>
    inter_subset_inter Subset.rfl (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h))
  rw [← he,hm.measure_iUnion]
  apply iSup_le
  intro m
  have ht := trim (B := Metric.closedBall (0:ℝ) (m:ℝ)) measurableSet_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne h
  exact le_of_tendsto_of_tendsto' ht (ENNReal.tendsto_ofReal hl)
    fun k => (measure_mono inter_subset_left).trans (hb k)

lemma lost_limit (hu : Body U) (hw : ∀ m, Body (W m)) (hi : ∀ m, W m ⊆ U)
    (hw' : ∀ z, ∀ᶠ m in atTop, z ∈ W m ↔ z ∈ U) (h : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun m => lost (W m) (draw (f m))) atTop (𝓝 (lost U (draw u))) := by
  have hs (v : Marks N) : MeasurableSet (Prod.fst ⁻¹' draw v : Region) :=
    (draw_open v).measurableSet.preimage measurable_fst
  have ht : Tendsto (fun m => volume (W m \ Prod.fst ⁻¹' draw (f m))) atTop
      (𝓝 (volume (U \ Prod.fst ⁻¹' draw u))) := by
    refine tendsto_measure_of_ae_tendsto_indicator atTop
      (hu.opens.measurableSet.diff (hs u))
      (fun m => (hw m).opens.measurableSet.diff (hs _)) hu.opens.measurableSet hu.finite
      (Eventually.of_forall fun m => sdiff_subset.trans (hi m)) ?_
    filter_upwards [draw_fst h] with z hz
    exact ((hw' z).and hz).mono fun _ hm => and_congr hm.1 (not_congr hm.2)
  exact (ENNReal.tendsto_toReal (measure_ne_top_of_subset sdiff_subset hu.finite)).comp ht

end FlatContainers.Plane.Footprint
#print axioms FlatContainers.Plane.Footprint.length_limit
#print axioms FlatContainers.Plane.Footprint.lost_limit
end


/-!
Arbitrary planar open sets are exhausted by bounded subsets. The
same list of intervals works for every strictly sub-window level.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {P t E V L : ℝ} {N j : ℕ}

set_option maxHeartbeats 450000 in
theorem planar (hu : Body U) (hv : area U = V) (hE : 18 ≤ E) :
    ∃ H, Bands (arcs E-1) H ∧ volume.real H ≤ Real.sqrt V*Real.sqrt (allowance (arcs E-1)) ∧
      ∀ j, 1 ≤ j → V*Dirichlet.eigen U j < E →
        Aperture.best j ≤ (V-lost U H/100)*Dirichlet.eigen U j := by
  obtain ⟨z,hz⟩ := hu.inhabited
  let W := fun m : ℕ => U ∩ Metric.ball z ((m:ℝ)+1)
  have hw (m : ℕ) : Body (W m) :=
    ⟨hu.toRegular.subset inter_subset_left (hu.opens.inter Metric.isOpen_ball),
      ⟨z,hz,Metric.mem_ball_self (by positivity)⟩⟩
  have hw' (m : ℕ) : Bornology.IsBounded (W m) :=
    Metric.isBounded_ball.subset inter_subset_right
  have hi (m : ℕ) : W m ⊆ U := inter_subset_left
  have he (x : Point) : ∀ᶠ m in atTop, x ∈ W m ↔ x ∈ U := by
    obtain ⟨k,hk⟩ := exists_nat_gt (dist x z)
    filter_upwards [eventually_ge_atTop k] with m hm
    have hh : x ∈ Metric.ball z ((m:ℝ)+1) := by
      exact hk.trans ((Nat.cast_le.mpr hm).trans_lt (lt_add_one _))
    exact ⟨fun h => h.1,fun h => ⟨h,hh⟩⟩
  let R := fun m : ℕ => V+1/((m:ℝ)+1)
  have hr (m : ℕ) : area (W m) < R m :=
    (measureReal_mono (hi m) hu.finite).trans_lt (hv.trans_lt (lt_add_of_pos_right _ (by positivity)))
  have ht : Tendsto R atTop (𝓝 V) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add V
  choose H hh hl hb using fun m => bounded (hw m) (hw' m) (hr m) hE
  choose f hf using fun m => (hh m).encode
  obtain ⟨u,φ,hφ,h⟩ := CompactSpace.tendsto_subseq f
  have hp := hφ.tendsto_atTop
  have hm := ht.comp hp
  have hx : volume (draw u) ≤ ENNReal.ofReal (Real.sqrt V*Real.sqrt (allowance (arcs E-1))) := by
    refine length_limit h (hm.sqrt.mul_const _) fun m => ?_
    change volume (draw (f (φ m))) ≤ ENNReal.ofReal (Real.sqrt (R (φ m))*_)
    rw [hf]
    exact (ENNReal.ofReal_toReal (hh _).finite).symm.trans_le (ENNReal.ofReal_le_ofReal (hl _))
  have hd := decode (ne_of_lt (hx.trans_lt ENNReal.ofReal_lt_top))
  have hy : volume.real (draw u) ≤ Real.sqrt V*Real.sqrt (allowance (arcs E-1)) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal (by positivity))
  refine ⟨draw u,hd,hy,?_⟩
  intro j hj he'
  have hg : Tendsto (fun m => Dirichlet.eigen (W (φ m)) j) atTop (𝓝 (Dirichlet.eigen U j)) :=
    (Dirichlet.exhaustion hu j z hz).comp hp
  have hk := lost_limit (W := W ∘ φ) hu (fun _ => hw _) (fun _ => hi _)
    (fun x => hp.eventually (he x)) h
  refine ge_of_tendsto ((hm.sub (hk.div_const 100)).mul hg) ?_
  filter_upwards [(hm.mul hg).eventually (gt_mem_nhds he')] with m hcost
  change Aperture.best j ≤ (R (φ m)-lost (W (φ m)) (draw (f (φ m)))/100)*
    Dirichlet.eigen (W (φ m)) j
  rw [hf]
  exact hb _ j hj hcost.le

end FlatContainers.Plane.Footprint
#print axioms FlatContainers.Plane.Footprint.planar
end


/-!
A closed window is handled by increasing the budget up to the
next multiple of twelve before applying the open-window bound.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {H : Set ℝ} {a b E V : ℝ} {N j : ℕ}

def quota (E : ℝ) := ⌊E/12⌋₊

lemma ceiling (hE : 18 ≤ E) : 1 ≤ quota E :=
  Nat.le_floor (by push_cast; linarith only [hE])

lemma ceiling_weight (hE : 18 ≤ E) : allowance (quota E) < 5*E/12 := by
  refine (allowance_lt (ceiling hE)).trans_le ?_
  linarith only [show (quota E:ℝ) ≤ E/12 from Nat.floor_le (by linarith only [hE])]

theorem closed (hu : Body U) (hv : area U = V) (hE : 18 ≤ E) :
    ∃ H, Bands (quota E) H ∧ volume.real H ≤ Real.sqrt V*Real.sqrt (allowance (quota E)) ∧
      ∀ j, 1 ≤ j → V*Dirichlet.eigen U j ≤ E →
        Aperture.best j ≤ (V-lost U H/100)*Dirichlet.eigen U j := by
  let k := quota E
  let L : ℝ := 12*((k+1:ℕ):ℝ)
  have he : E < L := by
    have hh : E/12 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold L
    push_cast
    linarith only [hh]
  have hh : arcs L - 1 = k := by
    rw [arcs,show L/12 = ((k+1:ℕ):ℝ) by unfold L; ring,Nat.ceil_natCast]
    omega
  obtain ⟨H,h,hl,hb⟩ := planar hu hv (hE.trans he.le)
  rw [hh] at h hl
  exact ⟨H,h,hl,fun j hj he' => hb j hj (he'.trans_lt he)⟩

def coord (a b : ℝ) (z : Point) := a*z.1+b*z.2

def waste (a b : ℝ) (U : Region) (H : Set ℝ) :=
  area (U \ coord a b ⁻¹' H)

lemma waste_rot (h : a^2+b^2 = 1) :
    lost (rot a b '' U) H = waste a b U H := by
  have hh : rot a b '' U \ Prod.fst ⁻¹' H = rot a b '' (U \ coord a b ⁻¹' H) := by
    have he (z : Point) : (rot a b z).1 = coord a b z := by
      simp [rot,Matrix.toLin_finTwoProd_apply,coord]
    ext x
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,h⟩
      exact ⟨z,⟨hz,by simpa only [mem_preimage,he] using h⟩,rfl⟩
    · rintro ⟨z,⟨hz,h⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,by simpa only [mem_preimage,he] using h⟩
  simp only [lost,waste,hh,area,measureReal_def,area_rot h]

theorem direction (hu : Body U) (hv : area U = V) (hE : 18 ≤ E)
    (h : a^2+b^2 = 1) :
    ∃ H, Bands (quota E) H ∧ volume.real H ≤ Real.sqrt V*Real.sqrt (allowance (quota E)) ∧
      ∀ j, 1 ≤ j → V*Dirichlet.eigen U j ≤ E →
        Aperture.best j ≤ (V-waste a b U H/100)*Dirichlet.eigen U j := by
  have hn : LinearMap.det (rot a b) ≠ 0 := (det_rot h).symm ▸ one_ne_zero
  have ho : IsOpen (rot a b '' U) :=
    ((rot a b).equivOfDetNeZero hn).toContinuousLinearEquiv.isOpenMap _ hu.opens
  have hy : Body (rot a b '' U) :=
    ⟨⟨ho,by rw [area_rot h]; exact hu.finite⟩,hu.inhabited.image _⟩
  have ha : area (rot a b '' U) = V := by
    simpa only [area,measureReal_def,area_rot h] using hv
  obtain ⟨H,hh,hl,hb⟩ := closed hy ha hE
  refine ⟨H,hh,hl,?_⟩
  intro j hj he
  have hi : Dirichlet.eigen (rot a b '' U) j = Dirichlet.eigen U j := by
    refine le_antisymm (Dirichlet.Turn.inequality h hu j) ?_
    have hi := Dirichlet.Turn.inequality (c := a) (s := -b) (by rwa [neg_sq]) hy j
    rw [Dirichlet.Turn.invert h] at hi
    exact hi
  have hr := hb j hj (by rwa [hi])
  rwa [hi,waste_rot h] at hr

end FlatContainers.Plane.Footprint
#print axioms FlatContainers.Plane.Footprint.ceiling_weight
#print axioms FlatContainers.Plane.Footprint.closed
#print axioms FlatContainers.Plane.Footprint.direction
end


/-!
Two perpendicular lists control the area outside a union of
rectangles. Each exact planar minimizer is confined to their closure.
-/
noncomputable section
namespace FlatContainers.Plane.Footprint
open Real MeasureTheory Set Filter Sections Slices Roll
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {H : Set ℝ} {a b E V : ℝ} {N j : ℕ}

theorem grid (hu : Body U) (hv : area U = V) (hE : 18 ≤ E) :
    ∃ H K, Bands (quota E) H ∧ Bands (quota E) K ∧
      volume.real H ≤ Real.sqrt V*Real.sqrt (allowance (quota E)) ∧
      volume.real K ≤ Real.sqrt V*Real.sqrt (allowance (quota E)) ∧
      ∀ j, 1 ≤ j → V*Dirichlet.eigen U j ≤ E →
        area (U \ (H ×ˢ K)) * Dirichlet.eigen U j ≤
          200*(V*Dirichlet.eigen U j-Aperture.best j) := by
  obtain ⟨H,hh,hl,hb⟩ := closed hu hv hE
  obtain ⟨K,hk,hl',hb'⟩ := direction hu hv hE (show (0:ℝ)^2+1^2 = 1 by norm_num)
  refine ⟨H,K,hh,hk,hl,hl',?_⟩
  have he : U \ (H ×ˢ K) ⊆ (U \ Prod.fst ⁻¹' H) ∪ (U \ coord 0 1 ⁻¹' K) := by
    rintro z ⟨hz,hz'⟩
    by_cases h : z.1 ∈ H
    · exact Or.inr ⟨hz,fun hh => hz' ⟨h,by simpa [coord] using hh⟩⟩
    · exact Or.inl ⟨hz,h⟩
  have h₀ : area (U \ (H ×ˢ K)) ≤ lost U H + waste 0 1 U K :=
    (measureReal_mono he (measure_ne_top_of_subset
      (union_subset sdiff_subset sdiff_subset) hu.finite)).trans (measureReal_union_le _ _)
  intro j hj he
  linarith only [hb j hj he,hb' j hj he,mul_le_mul_of_nonneg_right h₀ (Dirichlet.nonneg hu j)]

theorem concentrated (hu : Body U) (hv : area U = V) (hj : 1 ≤ j)
    (he : V*Dirichlet.eigen U j ≤ E) :
    ∃ H K, Bands (quota E) H ∧ Bands (quota E) K ∧
      volume.real H ≤ Real.sqrt V*Real.sqrt (allowance (quota E)) ∧
      volume.real K ≤ Real.sqrt V*Real.sqrt (allowance (quota E)) ∧
      area (U \ (H ×ˢ K)) * Aperture.best j ≤
        200*V*(V*Dirichlet.eigen U j-Aperture.best j) ∧
      (V*Dirichlet.eigen U j = Aperture.best j → U ⊆ closure (H ×ˢ K)) := by
  have hv' : 0 < V := hv ▸ hu.pos
  have h := Aperture.lower hu hj
  rw [hv] at h
  have hE : 18 ≤ E := by linarith only [Aperture.ground hj,h,he]
  obtain ⟨H,K,hh,hk,hl,hl',hc⟩ := grid hu hv hE
  have hb : area (U \ (H ×ˢ K)) * Aperture.best j ≤
      200*V*(V*Dirichlet.eigen U j-Aperture.best j) := by
    have hm : 0 ≤ area (U \ (H ×ˢ K)) := measureReal_nonneg
    linarith only [mul_le_mul_of_nonneg_left h hm,
      mul_le_mul_of_nonneg_left (hc j hj he) hv'.le]
  refine ⟨H,K,hh,hk,hl,hl',hb,?_⟩
  intro hi z hz
  by_contra hn
  have ho : Body (U \ closure (H ×ˢ K)) :=
    ⟨hu.toRegular.subset sdiff_subset (hu.opens.sdiff isClosed_closure),⟨z,hz,hn⟩⟩
  have hp : 0 < area (U \ (H ×ˢ K)) := ho.pos.trans_le
    (measureReal_mono (sdiff_subset_sdiff Subset.rfl subset_closure)
      (measure_ne_top_of_subset sdiff_subset hu.finite))
  rw [hi,sub_self,mul_zero] at hb
  exact (mul_pos hp (Aperture.positive hj)).not_ge hb

end FlatContainers.Plane.Footprint
#print axioms FlatContainers.Plane.Footprint.grid
#print axioms FlatContainers.Plane.Footprint.concentrated
