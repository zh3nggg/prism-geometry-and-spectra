import Gpt.FlatDomainGapOpening

/-!
Physical scaling fixes the area coefficient. Enlarging a domain
decreases every level in a fixed phase by graph inclusion.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Deck

open Real MeasureTheory Set Filter Sections Slices Cylinder
open scoped ENNReal NNReal Topology Pointwise

variable {U W : Region} {x E t g V : ℝ} {j : ℕ} (c : Deck)

lemma land_scale (U : Region) (ht : 0 < t) (x g : ℝ) :
    land (t • U) (t*g) (t*x) = t^2 * land U g x := by
  have he : (t • U) ∩ strip (t*x) (t*x+t*g) = t • (U ∩ strip x (x+g)) := by
    rw [← mul_add]
    ext z
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hh⟩
      change t*y.1 ∈ Ioo (t*x) (t*(x+g)) at hh
      exact ⟨y,⟨hy,(mul_lt_mul_iff_right₀ ht).mp hh.1,(mul_lt_mul_iff_right₀ ht).mp hh.2⟩,rfl⟩
    · rintro ⟨y,⟨hy,hh⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,mul_lt_mul_of_pos_left hh.1 ht,mul_lt_mul_of_pos_left hh.2 ht⟩
  rw [land,he,area_scale ht]
  rfl

theorem across_cost (ho : c.Opened U) (hv : area (c.slit U 0) = V) (ha : c.Across U)
    (hj : 1 ≤ j) (hE : 18 ≤ E) (he : V*c.eigen U j ≤ E) (hg : 0 < g)
    (hp : Real.sqrt V * Real.sqrt (Family.Aperture.rate*E) + E/8*g < c.P) :
    ∃ x, 0 ≤ x ∧ x+g ≤ c.P ∧
      Aperture.best j ≤ (V-land U g x/100)*c.eigen U j := by
  let t := Real.sqrt V
  have hv' : 0 < V := hv ▸ ho.base.pos
  have ht : 0 < t := Real.sqrt_pos.mpr hv'
  have ht' : t^2 = V := Real.sq_sqrt hv'.le
  let D := c.stretch (inv_pos.mpr ht)
  let W := t⁻¹ • U
  have hw : D.Opened W := c.stretch_open (inv_pos.mpr ht) ho
  have hu : UnitArea (D.slit W 0) := by
    refine ⟨hw.base,?_⟩
    unfold D W
    rw [c.slit_scale,area_scale (inv_pos.mpr ht),hv,inv_pow,ht',inv_mul_cancel₀ hv'.ne']
  have h₀ : Real.sqrt (Family.Aperture.rate*E) + E/8*(t⁻¹*g) < D.P := by
    change _ < t⁻¹*c.P
    rw [lt_inv_mul_iff₀ ht,mul_add,mul_left_comm t (E/8),mul_inv_cancel_left₀ ht.ne']
    exact hp
  have h₁ : D.eigen W j ≤ V*c.eigen U j := by
    have hh := c.scale (inv_pos.mpr ht) ho j
    rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos ht),ht'] at hh
    exact hh
  obtain ⟨y,hy,hy',hh⟩ := D.lower_unit hw hu (c.stretch_across (inv_pos.mpr ht) ha)
    hE (mul_pos (inv_pos.mpr ht) hg) h₀
  have hh' := hh j hj (h₁.trans he)
  have hc : 0 < 1-land W (t⁻¹*g) y/100 :=
    pos_of_mul_pos_left ((Aperture.positive hj).trans_le hh') ((D.compact hw).nonneg _)
  have hx : t*y+g ≤ c.P := by
    have h := (le_inv_mul_iff₀ ht).mp (show y+t⁻¹*g ≤ t⁻¹*c.P from hy')
    rwa [mul_add,mul_inv_cancel_left₀ ht.ne'] at h
  have hs : land U g (t*y) = V*land W (t⁻¹*g) y := by
    have h := land_scale W ht y (t⁻¹*g)
    unfold W at h
    rwa [smul_inv_smul₀ ht.ne',mul_inv_cancel_left₀ ht.ne',ht'] at h
  refine ⟨_,mul_nonneg ht.le hy,hx,hh'.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left h₁ hc.le).trans (by rw [hs]; exact le_of_eq (by ring))

lemma domain_inclusion (h : U ⊆ W) : c.closed U ≤ c.closed W := by
  have hm : c.tests U ≤ c.tests W := by
    rintro p ⟨hp,q,hq,he⟩
    exact ⟨hp,q,Sob.test_mono h hq,he⟩
  exact closure_mono hm

theorem antitone (ho : c.Opened U) (h : U ⊆ W) (j : ℕ) :
    c.eigen W j ≤ c.eigen U j := by
  let I : c.space U →ₗ[ℂ] c.space W :=
    Submodule.inclusion (Submodule.map_mono (c.domain_inclusion h))
  apply le_csInf (c.trials ho.per ho.base j)
  rintro a ⟨ha,R,hr,he⟩
  apply (c.form W).minmax
  refine ⟨ha,I.comp R,?_,?_⟩
  · intro x y heq
    exact hr (Subtype.ext (congrArg (fun z : c.space W => z.val) heq))
  · intro x
    have hh : c.grad W (I (R x)) = c.grad U (R x) :=
      c.grad_eq (c.domain_inclusion h (c.grad_mem (R x)))
    change ‖c.grad W (I (R x))‖^2 ≤ a * ‖I (R x)‖^2
    rw [hh]
    exact he x

end FlatContainers.Plane.Roll.Deck
#print axioms FlatContainers.Plane.Roll.Deck.across_cost
#print axioms FlatContainers.Plane.Roll.Deck.antitone
end


/-!
Enlarge by a horizontal band of arbitrarily small area to remove
the full-projection hypothesis. Strict inequalities in the available
length absorb the small change in both area and energy window.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Deck

open Real MeasureTheory Set Filter Sections Slices Cylinder
open scoped ENNReal NNReal Topology Pointwise

variable {U W : Region} {x E t g V L : ℝ} {j : ℕ} (c : Deck)

lemma add_band (ho : c.Opened U) (hv : area (c.slit U 0) < L) :
    ∃ W, c.Opened W ∧ U ⊆ W ∧ area (c.slit W 0) ≤ L ∧ c.Across W := by
  let a := (L-area (c.slit U 0))/c.P
  have ha : 0 < a := div_pos (sub_pos.mpr hv) c.pos
  let W := U ∪ Prod.snd ⁻¹' Ioo 0 a
  let R : Region := Ioo 0 c.P ×ˢ Ioo 0 a
  have hr : volume R ≠ ⊤ ∧ area R = L-area (c.slit U 0) := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Ioo 0 c.P ×ˢ Ioo 0 a) ≠ ⊤ ∧
      (((volume : Measure ℝ).prod (volume : Measure ℝ))
        (Ioo 0 c.P ×ˢ Ioo 0 a)).toReal = _
    rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,sub_zero,sub_zero,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal c.pos.le]
    exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      mul_div_cancel₀ _ c.pos.ne'⟩
  have hh : c.slit W 0 = c.slit U 0 ∪ R := by
    have h : Prod.snd ⁻¹' Ioo 0 a ∩ strip 0 (0+c.P) = R := by
      ext z
      simp [strip,R,and_comm]
    unfold W
    rw [slit,union_inter_distrib_right,h]
    rfl
  have hw : IsOpen W := ho.opens.union (isOpen_Ioo.preimage continuous_snd)
  have hper : c.Periodic W := by
    intro z
    simp only [W,mem_union,mem_preimage,ho.per z,Prod.snd_add,step,add_zero]
  have hb : Body (c.slit W 0) := by
    refine ⟨⟨c.slit_open hw 0,?_⟩,?_⟩
    · rw [hh]
      exact measure_union_ne_top ho.base.finite hr.1
    · rw [hh]
      exact ho.base.inhabited.mono subset_union_left
  refine ⟨W,⟨hw,hper,hb⟩,subset_union_left,?_,?_⟩
  · rw [hh]
    have h := measureReal_union_le (μ := volume) (c.slit U 0) R
    change area (c.slit U 0 ∪ R) ≤ area (c.slit U 0) + area R at h
    linarith only [h,hr.2]
  · exact fun _ _ => ⟨a/2,Or.inr ⟨half_pos ha,half_lt_self ha⟩⟩

theorem strip_cost (ho : c.Opened U) (hv : area (c.slit U 0) = V)
    (hj : 1 ≤ j) (hE : 18 ≤ E) (he : V*c.eigen U j ≤ E) (hg : 0 < g)
    (hp : Real.sqrt V * Real.sqrt (Family.Aperture.rate*E) + E/8*g < c.P)
    (hx : Light U c.P g x) :
    Aperture.best j ≤ (V-land U g x/100)*c.eigen U j := by
  by_contra! h
  have hv' : 0 < V := hv ▸ ho.base.pos
  let q := fun r : ℝ => r/V*E
  let f := fun r => Real.sqrt r * Real.sqrt (Family.Aperture.rate*q r) + q r/8*g
  have hq : q V = E := by rw [show q V = V/V*E from rfl,div_self hv'.ne',one_mul]
  have hf : Continuous f := by unfold f q; fun_prop
  have hb : Continuous (fun r => (r-land U g x/100)*c.eigen U j) := by fun_prop
  have ha : f V < c.P := by unfold f; rwa [hq]
  obtain ⟨L,hL,h₀,h₁⟩ : ∃ L, V < L ∧ f L < c.P ∧
      (L-land U g x/100)*c.eigen U j < Aperture.best j := by
    have hy : ∀ᶠ r in 𝓝[>] V, V < r ∧ f r < c.P ∧
        (r-land U g x/100)*c.eigen U j < Aperture.best j :=
      (show ∀ᶠ r in 𝓝[>] V, V < r from self_mem_nhdsWithin).and ((hf.continuousWithinAt.eventually (gt_mem_nhds ha)).and
        (hb.continuousWithinAt.eventually (gt_mem_nhds h)))
    exact hy.exists
  obtain ⟨W,hw,hi,hL',ha'⟩ := c.add_band ho (hv.trans_lt hL)
  have ht := c.antitone ho hi j
  have ht' : 0 ≤ c.eigen U j := (c.compact ho).nonneg _
  have hq' : E ≤ q L := by
    apply (show E = q V from hq.symm).trans_le
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL.le hv'.le)
      (by linarith only [hE])
  have he' : area (c.slit W 0)*c.eigen W j ≤ q L := by
    refine (mul_le_mul_of_nonneg_left ht hw.base.pos.le).trans ?_
    refine (mul_le_mul_of_nonneg_right hL' ht').trans ?_
    have hl := mul_le_mul_of_nonneg_left he (div_nonneg (hv'.trans hL).le hv'.le)
    rw [← mul_assoc,div_mul_cancel₀ _ hv'.ne'] at hl
    exact hl
  have hp' : Real.sqrt (area (c.slit W 0)) * Real.sqrt (Family.Aperture.rate*q L) +
      q L/8*g < c.P := by
    exact lt_of_le_of_lt (add_le_add_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hL') (Real.sqrt_nonneg _)) _) h₀
  obtain ⟨y,hy,hy',hh⟩ := c.across_cost hw rfl ha' hj (hE.trans hq') he' hg hp'
  have hy₀ : land U g x ≤ land W g y := by
    refine (hx.minimal y hy hy').trans ?_
    have hs : W ∩ strip y (y+g) ⊆ c.slit W 0 := by
      rintro z ⟨hz,hz'⟩
      refine ⟨hz,?_⟩
      rw [zero_add]
      exact ⟨hy.trans_lt hz'.1,hz'.2.trans_le hy'⟩
    exact measureReal_mono (inter_subset_inter hi Subset.rfl) (measure_ne_top_of_subset hs hw.base.finite)
  have hc : 0 ≤ area (c.slit W 0)-land W g y/100 :=
    (pos_of_mul_pos_left ((Aperture.positive hj).trans_le hh) ((c.compact hw).nonneg _)).le
  exact h₁.not_ge (hh.trans ((mul_le_mul_of_nonneg_left ht hc).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hy₀,hL']) ht')))

end FlatContainers.Plane.Roll.Deck
#print axioms FlatContainers.Plane.Roll.Deck.strip_cost
end


/-!
The penalty uses a horizontal interval selected from the domain
alone. It holds for every finite-dimensional ambient unitary operator
and every spectral entry within the stated price window.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Deck

open Real MeasureTheory Set Filter Sections Slices Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

universe u

variable {U : Region} {x E t g V L : ℝ} {d j n : ℕ} (c : Deck)

lemma vector_cost (T : Twist d) (ho : T.base.Opened U) (hv : area (T.base.slit U 0) = V)
    (hd : 1 ≤ d) (hj : 1 ≤ j) (hE : 18 ≤ E)
    (he : V*T.level U j ≤ E) (hg : 0 < g)
    (hp : Real.sqrt V * Real.sqrt (Family.Aperture.rate*E) + E/8*g < T.P)
    (hx : Light U T.P g x) :
    Aperture.best (index d j) ≤ (V-land U g x/100)*T.level U j := by
  obtain ⟨i,hi⟩ := T.row ho hd hj
  have hh : (T.line i).Opened U := T.base.phase_open ho (T.α i)
  have hn : 1 ≤ index d j := Nat.succ_pos _
  have hv' : 0 < V := hv ▸ ho.base.pos
  have h := (T.line i).strip_cost hh hv hn hE
    ((mul_le_mul_of_nonneg_left hi hv'.le).trans he) hg hp hx
  have hc : 0 < V-land U g x/100 :=
    pos_of_mul_pos_left ((Aperture.positive hn).trans_le h) (((T.line i).compact hh).nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left hi hc.le)

def permitted (V E P g : ℝ) : Prop :=
  0 < g ∧ Real.sqrt V * Real.sqrt (Family.Aperture.rate*E) + E/8*g < P

lemma permitted_bound (hE : 18 ≤ E) (hg : permitted V E c.P g) : g ≤ c.P := by
  apply le_of_lt
  refine lt_of_le_of_lt ?_ hg.2
  have hh := mul_le_mul_of_nonneg_right (show 1 ≤ E/8 by linarith only [hE]) hg.1.le
  rw [one_mul] at hh
  exact hh.trans (le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem joint (ho : c.Opened U) (hv : area (c.slit U 0) = V) (hE : 18 ≤ E)
    (hg : permitted V E c.P g) :
    ∃ x, Light U c.P g x ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → V*(model c R h).level U i ≤ E →
          Aperture.best (index r i) ≤ (V-land U g x/100)*(model c R h).level U i := by
  obtain ⟨x,hx⟩ := light_exists ho.base (c.permitted_bound hE hg)
  refine ⟨x,hx,?_⟩
  intro X _ _ _ R r h hr i hi he
  have hh : (model c R h).base.Opened U :=
    c.periodic_bundle ho (Classical.choice (frame R h)).α
  exact vector_cost _ hh hv hr hi hE he hg.1 hg.2 hx

lemma entry (T : Twist d) (ho : T.base.Opened U) (hv : area (T.base.slit U 0) = V)
    (hd : 1 ≤ d) (hj : 1 ≤ j) (hE : 18 ≤ E)
    (he : V*T.level U j ≤ E) (hg : permitted V E T.P g)
    (hx : Light U T.P g x) :
    land U g x * T.level U j ≤ 100 * (V*T.level U j - Aperture.best (index d j)) := by
  linarith only [vector_cost T ho hv hd hj hE he hg.1 hg.2 hx]

end FlatContainers.Plane.Roll.Deck
#print axioms FlatContainers.Plane.Roll.Deck.joint
#print axioms FlatContainers.Plane.Roll.Deck.entry
end


/-!
Quantitative spectral exclusion of mass from a whole interval.
When equality holds the corresponding open strip is empty.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Deck

open Real MeasureTheory Set Filter Sections Slices Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {x E t g V L P : ℝ} {d j n : ℕ} (c : Deck)

def spare (V E P : ℝ) :=
  4*(P-Real.sqrt V*Real.sqrt (Family.Aperture.rate*E))/E

theorem spare_permitted (hv : 0 < V) (he : 0 < E) (hp : Family.Aperture.rate*V*E < P^2)
    (hp' : 0 < P) : permitted V E P (spare V E P) := by
  have hh : Real.sqrt V*Real.sqrt (Family.Aperture.rate*E) < P := by
    refine lt_of_not_ge ?_
    intro h
    have hz := pow_le_pow_left₀ hp'.le h 2
    rw [mul_pow,Real.sq_sqrt hv.le,Real.sq_sqrt
      (mul_nonneg Family.Aperture.rate_pos.le he.le)] at hz
    linarith only [hz,hp]
  refine ⟨div_pos (mul_pos (by norm_num) (sub_pos.mpr hh)) he,?_⟩
  have h : E/8*spare V E P = (P-Real.sqrt V*Real.sqrt (Family.Aperture.rate*E))/2 := by
    unfold spare
    field_simp
    ring
  rw [h]
  linarith only [hh]

theorem empty_strip (ho : c.Opened U) (hx : Light U c.P g x)
    (hm : land U g x ≤ 0) : U ∩ strip x (x+g) = ∅ := by
  by_contra! h
  have hs : U ∩ strip x (x+g) ⊆ c.slit U 0 := by
    rintro z ⟨hz,hz'⟩
    refine ⟨hz,?_⟩
    rw [zero_add]
    exact ⟨hx.left.trans_lt hz'.1,hz'.2.trans_le hx.right⟩
  have hh : Body (U ∩ strip x (x+g)) :=
    ⟨⟨ho.opens.inter (strip_open _ _),measure_ne_top_of_subset hs ho.base.finite⟩,
      h⟩
  exact hh.pos.not_ge hm

theorem scarcity (T : Twist d) (hd : 1 ≤ d) (hj : 1 ≤ j) (hi : index d j = n)
    (hu : Aperture.qualifies T.base V U) (hE : 18 ≤ E)
    (he : V*T.level U j ≤ E) (hg : permitted V E T.P g)
    (hx : Light U T.P g x) :
    Aperture.best n ≤ V*T.level U j ∧
    land U g x * Aperture.best n ≤ 100 * V * (V*T.level U j-Aperture.best n) ∧
    (V*T.level U j = Aperture.best n → U ∩ strip x (x+g) = ∅) := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  have hv : 0 < V := hu.2 ▸ hu.1.base.pos
  have hl := entry T hu.1 hu.2 hd hj hE he hg hx
  rw [hi] at hl
  have hm : 0 ≤ land U g x := measureReal_nonneg
  have ht : 0 ≤ T.level U j := by
    obtain ⟨i,hi'⟩ := T.row hu.1 hd hj
    exact (((T.line i).compact (T.base.phase_open hu.1 (T.α i))).nonneg _).trans hi'
  have hb : Aperture.best n ≤ V*T.level U j := by linarith only [hl,mul_nonneg hm ht]
  have hs : land U g x * Aperture.best n ≤
      100 * V * (V*T.level U j-Aperture.best n) := by
    linarith only [mul_le_mul_of_nonneg_left hb hm,mul_le_mul_of_nonneg_left hl hv.le]
  refine ⟨hb,hs,fun h => T.base.empty_strip hu.1 hx ?_⟩
  rw [h,sub_self,mul_zero] at hs
  apply le_of_mul_le_mul_right _ (Aperture.positive hn)
  rwa [zero_mul]

theorem room (hv : 0 < V) (hn : 1 ≤ n) (hp : 247*V*Aperture.best n/396 ≤ c.P^2) :
    ∃ E, Aperture.best n < E ∧ permitted V E c.P (spare V E c.P) := by
  have hs := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right Family.Aperture.smaller hv)
    (Aperture.positive hn)
  have hl : Aperture.best n < c.P^2/(Family.Aperture.rate*V) := by
    rw [lt_div_iff₀ (mul_pos Family.Aperture.rate_pos hv)]
    linarith only [hs,hp]
  obtain ⟨E,hE,hE'⟩ := exists_between hl
  rw [lt_div_iff₀ (mul_pos Family.Aperture.rate_pos hv),mul_comm] at hE'
  exact ⟨E,hE,spare_permitted hv ((Aperture.positive hn).trans hE) hE' c.pos⟩

theorem stability (T : Twist d) (hv : 0 < V) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hi : index d j = n) (hp : 247*V*Aperture.best n/396 ≤ T.P^2) :
    ∃ E g, Aperture.best n < E ∧ 0 < g ∧
      ∀ X, Aperture.qualifies T.base V X → V*T.level X j ≤ E →
        ∃ x, 0 ≤ x ∧ x+g ≤ T.P ∧
          land X g x * Aperture.best n ≤ 100 * V * (V*T.level X j-Aperture.best n) ∧
          (V*T.level X j = Aperture.best n → X ∩ strip x (x+g) = ∅) := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  obtain ⟨E,hE,hg⟩ := T.base.room hv hn hp
  have h₀ : 18 ≤ E := le_trans (by linarith only [Aperture.ground hn]) hE.le
  refine ⟨E,_,hE,hg.1,fun X hx he => ?_⟩
  obtain ⟨x,hh⟩ := light_exists hx.1.base (T.base.permitted_bound h₀ hg)
  exact ⟨x,hh.left,hh.right,(scarcity T hd hj hi hx h₀ he hg hh).2⟩

end FlatContainers.Plane.Roll.Deck
#print axioms FlatContainers.Plane.Roll.Deck.spare_permitted
#print axioms FlatContainers.Plane.Roll.Deck.scarcity
#print axioms FlatContainers.Plane.Roll.Deck.stability
end


/-!
The constants and the geometric strip work simultaneously over all
ranks and operators with a prescribed scalar index.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Deck

open Real MeasureTheory Set Filter Sections Slices Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

universe u

variable {V : ℝ} {n : ℕ} (c : Deck)

theorem simultaneous (hv : 0 < V) (hn : 1 ≤ n) (hp : 247*V*Aperture.best n/396 ≤ c.P^2) :
    ∃ E g, Aperture.best n < E ∧ 0 < g ∧
      ∀ U, Aperture.qualifies c V U → ∃ x, Light U c.P g x ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ j, 1 ≤ j → index r j = n → V*(model c R h).level U j ≤ E →
          land U g x * Aperture.best n ≤ 100 * V * (V*(model c R h).level U j-Aperture.best n) ∧
          (V*(model c R h).level U j = Aperture.best n → U ∩ strip x (x+g) = ∅) := by
  obtain ⟨E,hE,hg⟩ := c.room hv hn hp
  have h₀ : 18 ≤ E := le_trans (by linarith only [Aperture.ground hn]) hE.le
  refine ⟨E,_,hE,hg.1,fun U hu => ?_⟩
  obtain ⟨x,hx⟩ := light_exists hu.1.base (c.permitted_bound h₀ hg)
  refine ⟨x,hx,?_⟩
  intro X _ _ _ R r h hr j hj hi he
  have hh : Aperture.qualifies (model c R h).base V U :=
    ⟨c.periodic_bundle hu.1 (Classical.choice (frame R h)).α,hu.2⟩
  exact (scarcity _ hr hj hi hh h₀ he hg hx).2

end FlatContainers.Plane.Roll.Deck
#print axioms FlatContainers.Plane.Roll.Deck.simultaneous
