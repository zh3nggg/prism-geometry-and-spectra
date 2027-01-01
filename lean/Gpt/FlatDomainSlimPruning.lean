import Gpt.FlatDomainSlimProjection
import Gpt.FlatDomainSlimInterior

/-!
Removing the auxiliary rectangle requires a spectral argument.
Near optimality first bounds the retained area from below.
The first-level bound then shows that the rectangle contributes
zero multiplicity below the last retained level.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y B : Region} {P E ε θ σ : ℝ} {n : ℕ}

lemma rank_zero (hb : Regular B)
    (hc : area B*S.value Y n < 18) : S.count B (S.value Y n) = 0 := by
  by_contra h
  have hh : 1 ≤ S.count B (S.value Y n) := Nat.one_le_iff_ne_zero.mpr h
  have hv := S.body_of_count hb hh
  have hw := (S.counts hv le_rfl).mp hh
  exact hc.not_ge ((S.fk hv).trans (mul_le_mul_of_nonneg_left hw hv.pos.le))

lemma only_main (hy : Body Y) (hx : Body X) (hb : Body B)
    (hd : Disjoint X B) (hi : Y ⊆ X ∪ B) (hn : 1 ≤ n) (hc : area B*S.value Y n < 18) :
    Body (X ∩ Y) ∧ S.LE n (X ∩ Y) Y := by
  have hx' := hx.toRegular.subset inter_subset_left (hx.opens.inter hy.opens)
  have hb' := hb.toRegular.subset inter_subset_left (hb.opens.inter hy.opens)
  have hd' : Disjoint (X ∩ Y) (B ∩ Y) := hd.mono inter_subset_left inter_subset_left
  have he : Y = (X ∩ Y) ∪ (B ∩ Y) := by
    rw [← union_inter_distrib_right,inter_eq_self_of_subset_right hi]
  have h₀ : S.count (B ∩ Y) (S.value Y n) = 0 := by
    apply rank_zero hb'
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (area_mono hb.toRegular inter_subset_left) (S.positive hy hn).le) hc
  have h₁ (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) : i ≤ S.count (X ∩ Y) (S.value Y i) := by
    have hh := S.direct hx' hb' hd' he hy hi
    have hh' := S.count_mono hb' (S.mono hy hi hi')
    omega
  have hu := S.body_of_count hx' (h₁ 1 le_rfl hn)
  exact ⟨hu,fun _ hi hi' => (S.counts hu hi).mp (h₁ _ hi hi')⟩

set_option maxHeartbeats 450000 in
theorem prune (hx : UnitArea X) (hy : Body Y) (hb : Body B)
    (hd : Disjoint X B) (ha : area B = ε) (hi : Y ⊆ X ∪ B)
    (hn : 1 ≤ n) (he : S.value X n ≤ E) (hnear : S.Near n σ X)
    (hl : θ+100*ε < σ) (hm : ε*E < 18*θ)
    (hs : 100*ε ≤ 1+ε-area Y)
    (hc : ∀ i, 1 ≤ i → i ≤ n →
      area Y*S.value Y i ≤ (1+ε-(1+ε-area Y)/100)*S.value X i) :
    Body (X ∩ Y) ∧ θ < area (X ∩ Y) ∧ S.LE n (normal (X ∩ Y)) X := by
  have hε : 0 < ε := ha ▸ hb.pos
  have hu : S.LE n (normal Y) X := by
    intro i hi hin
    rw [S.value_normal hy hi]
    refine (hc i hi hin).trans ?_
    exact mul_le_of_le_one_left (S.positive hx.toBody hi).le (by linarith only [hs])
  have hv := hnear _ (normal_unit hy) hu
  rw [S.value_normal hy le_rfl] at hv
  have hh := lt_of_mul_lt_mul_right (hv.trans_le (hc 1 le_rfl hn))
    (S.positive hx.toBody le_rfl).le
  unfold Spectrum.factor at hh
  have ht : θ+ε < area Y := by linarith only [hh,hl]
  have hp : area B*S.value Y n < 18 := by
    apply lt_of_mul_lt_mul_left _ hy.pos.le
    rw [ha,mul_left_comm]
    have h := (hu n hn le_rfl).trans he
    rw [S.value_normal hy hn] at h
    linarith only [mul_le_mul_of_nonneg_left h hε.le,ht,hε,hm]
  obtain ⟨hz,hz'⟩ := only_main hy hx.toBody hb hd hi hn hp
  refine ⟨hz,?_,(S.normalize_le hz hy (area_mono hy.toRegular inter_subset_right) hz').trans hu⟩
  have h₁ : area Y ≤ area (X ∩ Y) + area B := by
    have hh : Y ⊆ (X ∩ Y) ∪ B := by
      intro z hz
      rcases hi hz with h|h
      · exact Or.inl ⟨h,hz⟩
      · exact Or.inr h
    exact (area_mono (hz.toRegular.union hb.toRegular) hh).trans (measureReal_union_le _ _)
  linarith only [h₁,ha,ht]

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.only_main
#print axioms FlatContainers.Plane.Slim.prune
end


/-!
A short projection is left alone. For a longer projection, positive
area is necessarily lost in the cut. The auxiliary rectangle can be
chosen small enough to preserve a strict simultaneous improvement.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {X Y : Region} {P E L ε θ σ : ℝ} {n : ℕ}

lemma small_band {D x δ : ℝ} (hd : 0 < δ) (hx : x < E)
    (hl : D < L) (hθ : 0 < θ) (hσ : θ < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ (1+ε)*x ≤ E ∧ Real.sqrt (1+ε)*D ≤ L ∧
      θ+100*ε < σ ∧ ε*E < 18*θ ∧ 100*ε ≤ δ := by
  have hh {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f) (h : f 0 < b) :
      ∀ᶠ a in 𝓝[>] (0:ℝ), f a < b := hf.continuousWithinAt.eventually (gt_mem_nhds h)
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), (1+a)*x < E :=
    hh (f := fun a => (1+a)*x) (by fun_prop) (by simpa using hx)
  have hr : ∀ᶠ a in 𝓝[>] (0:ℝ), Real.sqrt (1+a)*D < L :=
    hh (f := fun a => Real.sqrt (1+a)*D) (by fun_prop) (by simpa using hl)
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), θ+100*a < σ :=
    hh (f := fun a => θ+100*a) (by fun_prop) (by simpa using hσ)
  have ht : ∀ᶠ a in 𝓝[>] (0:ℝ), a*E < 18*θ :=
    hh (f := fun a => a*E) (by fun_prop) (by simpa using mul_pos (by norm_num : (0:ℝ) < 18) hθ)
  have hm : ∀ᶠ a in 𝓝[>] (0:ℝ), 100*a < δ :=
    hh (f := fun a => 100*a) (by fun_prop) (by simpa using hd)
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  filter_upwards [self_mem_nhdsWithin,hh continuous_id one_pos,he,hr,hs,ht,hm]
    with a h₀ h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₀,h₁.le,h₂.le,h₃.le,h₄,h₅,h₆.le⟩

set_option maxHeartbeats 600000 in
theorem reduce_long (hx : UnitArea X) (hn : 1 ≤ n) (he : S.value X n < E)
    (hp : 0 < P) (hP : 2*Family.Aperture.rate*E < P^2)
    (hm : ∀ z ∈ X, 1 < z.2)
    (hs : ∀ z ∈ X, z.1 ∈ Ioo (Footprint.margin 2 E) (P-Footprint.margin 2 E))
    (hL : Real.sqrt (Footprint.allowance (arcs E - 1)) < L)
    (hθ : 0 < θ) (hσ : θ < σ) (h : ENNReal.ofReal L < volume (shadow X)) :
    ∃ B, Body B ∧ Disjoint X B ∧ θ+100*area B < σ ∧ area B*E < 18*θ ∧
    ∃ Y, Body Y ∧ Y ⊆ X ∪ B ∧ 100*area B < 1+area B-area Y ∧
      (∀ i, 1 ≤ i → i ≤ n →
        area Y*S.value Y i ≤ (1+area B-(1+area B-area Y)/100)*S.value X i) ∧
      volume (shadow (X ∩ Y)) ≠ ⊤ ∧ volume.real (shadow (X ∩ Y)) ≤ L := by
  have hL' := (Real.sqrt_nonneg _).trans_lt hL
  obtain ⟨δ,hd,hδ⟩ := missed hx.toBody hL'.le h
  obtain ⟨ε,hε,hε',he',hl,hh,ht,ha⟩ := small_band (half_pos hd) he hL hθ hσ
  have he₀ := (S.positive hx.toBody hn).trans he
  have h₀ : 1+ε ≤ 2 := by linarith only [hε']
  have h₁ : (1+ε)*Family.Aperture.rate*E < P^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ Family.Aperture.rate_pos.le) he₀.le) hP
  obtain ⟨B,hb,hb',ha',Y,hy,hi,hc,H,hH,hl',hf⟩ :=
    extended hx hn he' hp h₁ hε hε' hm
      (fun z hz => Ioo_subset_Ioo (Footprint.margin_le h₀)
        (sub_le_sub_left (Footprint.margin_le h₀) _) (hs z hz))
  have hs' : 100*ε < 1+ε-area Y := by
    have hu : X \ Prod.fst ⁻¹' H ⊆ (X ∪ B) \ Y := by
      rintro z ⟨hz,hz'⟩
      exact ⟨Or.inl hz,fun hh => hz' (hf z ⟨hz,hh⟩)⟩
    have hh := measureReal_mono hu (measure_ne_top_of_subset sdiff_subset
      (hx.toBody.union hb).finite)
    rw [measureReal_sdiff hi hy.opens.measurableSet (hx.toBody.union hb).finite] at hh
    change Footprint.lost X H ≤ area (X ∪ B)-area Y at hh
    rw [area_add hx.toRegular hb.toRegular hb',hx.unit,ha'] at hh
    exact (ha.trans_lt (half_lt_self hd)).trans_le ((hδ _ hH.opened.measurableSet hH.finite (hl'.trans hl)).trans hh)
  have hj : shadow (X ∩ Y) ⊆ H := image_subset_iff.mpr (fun z hz => hf z hz)
  refine ⟨B,hb,hb',?_,?_,Y,hy,hi,?_,?_,measure_ne_top_of_subset hj hH.finite,
    (measureReal_mono hj hH.finite).trans (hl'.trans hl)⟩ <;> rwa [ha']

set_option maxHeartbeats 600000 in
theorem trim (hx : UnitArea X) (hn : 1 ≤ n) (he : S.value X n < E)
    (hp : 0 < P) (hP : 2*Family.Aperture.rate*E < P^2)
    (hm : ∀ z ∈ X, 1 < z.2)
    (hs : ∀ z ∈ X, z.1 ∈ Ioo (Footprint.margin 2 E) (P-Footprint.margin 2 E))
    (hL : Real.sqrt (Footprint.allowance (arcs E - 1)) < L)
    (hθ : 0 < θ) (hσ : θ < σ) (hσ' : σ < 1) (hnear : S.Near n σ X) :
    ∃ Z, Body Z ∧ Z ⊆ X ∧ θ < area Z ∧ S.LE n (normal Z) X ∧
      volume (shadow Z) ≠ ⊤ ∧ volume.real (shadow Z) ≤ L := by
  have hL' := (Real.sqrt_nonneg _).trans_lt hL
  rcases le_or_gt (volume (shadow X)) (ENNReal.ofReal L) with h|h
  · have hh : S.LE n (normal X) X := by
      intro i hi _
      rw [S.value_normal hx.toBody hi,hx.unit,one_mul]
    exact ⟨X,hx.toBody,Subset.rfl,by rw [hx.unit]; exact hσ.trans hσ',hh,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hL'.le)⟩
  obtain ⟨B,hb,hd,hh,ht,Y,hy,hi,hs',hc,hf,hl⟩ :=
    reduce_long hx hn he hp hP hm hs hL hθ hσ h
  obtain ⟨hz,hz',hg⟩ := prune hx hy hb hd rfl hi hn he.le hnear hh ht hs'.le hc
  exact ⟨_,hz,inter_subset_left,hz',hg,hf,hl⟩

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.reduce_long
#print axioms FlatContainers.Plane.Slim.trim
end


/-!
Pack along one axis while preserving any previous bound in the
other coordinate. The translation used to create margins does not
change any of the input prices.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y : Region} {P E L M b θ σ : ℝ} {n : ℕ}

lemma place (hu : Body U) (hx : Thin U false M) (hy : Thin U true b) (hE : 0 < E) :
    ∃ z : Point, ∃ P : ℝ, 0 < P ∧ 2*Family.Aperture.rate*E < P^2 ∧
      (∀ w ∈ z +ᵥ U, 1 < w.2) ∧ (∀ w ∈ z +ᵥ U, w.1 ∈
        Ioo (Footprint.margin 2 E) (P-Footprint.margin 2 E)) ∧ Thin (z +ᵥ U) true b := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨r,hr⟩ := hy
  let m := Footprint.margin 2 E
  let P := 2*m+M+1
  obtain ⟨y,hy⟩ := hu.inhabited
  have hh : 0 < M := by linarith only [(hl y hy).1,(hl y hy).2]
  have hm : 0 ≤ m := by unfold m Footprint.margin; positivity
  have hp : m < P := by unfold P; linarith only [hm,hh]
  have hP : 2*Family.Aperture.rate*E < P^2 := by
    have hr := Family.Aperture.rate_pos
    rw [show 2*Family.Aperture.rate*E = m^2 from
      by unfold m; rw [Footprint.margin_eq (by norm_num),Real.sq_sqrt (by positivity)]]
    exact pow_lt_pow_left₀ hp hm (by decide)
  refine ⟨(m-l,1-r),P,hm.trans_lt hp,hP,?_,?_,⟨1,?_⟩⟩
  · rintro _ ⟨w,hw,rfl⟩
    change 1 < 1-r+w.2
    linarith only [show r < w.2 from (hr w hw).1]
  · rintro _ ⟨w,hw,rfl⟩
    change m-l+w.1 ∈ Ioo m (2*m+M+1-m)
    have h : l < w.1 ∧ w.1 < l+M := hl w hw
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  · rintro _ ⟨w,hw,rfl⟩
    change 1 < 1-r+w.2 ∧ 1-r+w.2 < 1+b
    have h : r < w.2 ∧ w.2 < r+b := hr w hw
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem step (hu : UnitArea U) (hn : 1 ≤ n) (he : S.value U n < E)
    (hx : Thin U false M) (hy : Thin U true b)
    (hL : Real.sqrt (Footprint.allowance (arcs E - 1)) < L)
    (hθ : 0 < θ) (hσ : θ < σ) (hσ' : σ < 1) (hnear : S.Near n σ U) :
    ∃ Y, Body Y ∧ θ < area Y ∧ S.LE n (normal Y) U ∧ Thin Y false L ∧ Thin Y true b := by
  obtain ⟨z,P,hp,hP,hm,hs,hb⟩ := place hu.toBody hx hy ((S.positive hu.toBody hn).trans he)
  have h : S.LE n (z +ᵥ U) U := fun _ hi _ => (S.translate z hu.toBody hi).le
  obtain ⟨Z,hz,hi,ha,hc,hf,hl⟩ := trim (hu.translate z) hn ((h n hn le_rfl).trans_lt he)
    hp hP hm hs hL hθ hσ hσ' (hnear.mono (hθ.trans hσ) hn h)
  obtain ⟨Y,hY,ha',hl',hb',hc'⟩ := shrink hz hf hl
  refine ⟨Y,hY,by rwa [ha'],?_,hl',hb' _ (hb.mono hi le_rfl)⟩
  refine Spectrum.LE.trans ?_ (hc.trans h)
  intro j hj _
  rw [S.value_normal hY hj,S.value_normal hz hj,ha']
  exact (congrArg (fun x => area Z*x) (hc' j hj)).le

lemma turn {A : Region} (hx : Thin A false L) (hy : Thin A true b) :
    Thin (rot 0 1 '' A) false b ∧ Thin (rot 0 1 '' A) true L := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨r,hr⟩ := hy
  refine ⟨⟨r,?_⟩,⟨-l-L,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    simpa [rot,Matrix.toLin_finTwoProd_apply,coord] using hr x hx
  · rintro _ ⟨x,hx,rfl⟩
    have hh : l < x.1 ∧ x.1 < l+L := hl x hx
    simp [rot,Matrix.toLin_finTwoProd_apply,coord]
    constructor <;> linarith only [hh.1,hh.2]

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.step
