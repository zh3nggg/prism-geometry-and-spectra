import Gpt.FlatDomainParetoRefine
import Gpt.FlatDomainTightBest

/-!
The geometric strip and replacement are chosen before the spectral
test. A single cut suffices at every phase, with no phase-dependent
choice of slit. Here we retain the ceiling quota in the width estimate.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Pareto

open Real MeasureTheory Set Filter Sections Slices Cylinder Deck Quota Dirichlet
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {x E t g V F : ℝ} {N : ℕ} (c : Deck)

def Budget (V F P g : ℝ) : Prop :=
  0 < g ∧ Real.sqrt V*Real.sqrt (need F)+(arcs F:ℝ)*g < P

lemma within (hF : 18 ≤ F) (hp : Budget V F c.P g) : g ≤ c.P := by
  apply le_of_lt
  refine lt_of_le_of_lt ?_ hp.2
  have hh : 1 ≤ (arcs F:ℝ) := by exact_mod_cast (arc_bounds hF).1
  exact (le_mul_of_one_le_left hp.1.le hh).trans (le_add_of_nonneg_left (by positivity))

lemma land_le (ho : c.Opened U) (hx : Light U c.P g x) :
    land U g x ≤ area (c.slit U 0) := by
  rw [← land_slit U hx.left hx.right]
  exact measureReal_mono inter_subset_left ho.base.finite

theorem wide_unit (ho : c.Opened U) (hu : UnitArea (c.slit U 0)) (ha : c.Across U)
    (hE : 18 ≤ E) (hg : 0 < g) (hp : Real.sqrt (need E) + (arcs E:ℝ)*g < c.P) :
    ∃ x b V, 0 ≤ x ∧ x+g ≤ c.P ∧ b ∈ Icc 0 c.P ∧
        Body V ∧ V ⊆ c.slit U b ∧ land U g x ≤ 1 - area V ∧
        ∀ (α : Phase) j, 1 ≤ j → (c.phaseTwist α).eigen U j ≤ E →
          area V * Dirichlet.eigen V j ≤ (1-(1-area V)/9)*(c.phaseTwist α).eigen U j := by
  obtain ⟨d⟩ := c.width_exists ho ha
  have hb : 1 ≤ arcs (max E 18) := by rw [max_eq_left hE]; exact (arc_bounds hE).1
  obtain ⟨p,hp'⟩ := (d.family hu).quantiles hb
  have hn : (arcs (max E 18):ℝ) ≤ (8*(arcs E:ℝ))/8 := by
    rw [max_eq_left hE]
    linarith
  have h₀ : Family.Aperture.rate*(8*arcs E) < (d.family hu).length^2 := by
    rw [d.period hu,identity]
    apply (Real.sqrt_lt (need_nonneg E) c.pos.le).mp
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hp
  obtain ⟨t,ht,hs⟩ := Family.Aperture.first (d.family hu) p hn h₀
  obtain ⟨x,hx,hx',hh⟩ := d.long_gap p ht.positive hg
    (by rw [max_eq_left hE,identity]; exact hp) hs
  obtain ⟨b,hb,hz⟩ := find_seam d p hu ht
  refine ⟨x,b,c.slit (kept d p t) b,hx,hx',hb,c.valid (kept_body d p ho hu ht) hb,
    fun _ h => ⟨h.1.1,h.2⟩,?_,?_⟩
  · rw [kept_area d p ho hu t hb,sub_sub_cancel]
    exact c.mass_strip hu d p hx hx' hh
  · intro α j hj hj'
    exact (c.phaseTwist α).gain_ninth (c.phase_open ho α) hu d p
      hp' ht hb hz hj hj'

theorem across (ho : c.Opened U) (hv : area (c.slit U 0) = V) (ha : c.Across U)
    (hF : 18 ≤ F) (hp : Budget V F c.P g) :
    ∃ x X, 0 ≤ x ∧ x+g ≤ c.P ∧ Body X ∧ area X = V ∧
      ∀ (α : Phase) j, 1 ≤ j → V*(c.phaseTwist α).eigen U j ≤ F →
        V*Dirichlet.eigen X j ≤ (V-land U g x/9)*(c.phaseTwist α).eigen U j := by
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
  have h₀ : Real.sqrt (need F)+(arcs F:ℝ)*(t⁻¹*g) < D.P := by
    change _ < t⁻¹*c.P
    rw [lt_inv_mul_iff₀ ht,mul_add,mul_left_comm t (arcs F:ℝ),mul_inv_cancel_left₀ ht.ne']
    exact hp.2
  obtain ⟨y,_,Z,hy,hy',_,hz,_,hh,hs⟩ := Pareto.wide_unit D hw hu
    (c.stretch_across (inv_pos.mpr ht) ha) hF (mul_pos (inv_pos.mpr ht) hp.1) h₀
  have hx : t*y+g ≤ c.P := by
    have h := (le_inv_mul_iff₀ ht).mp (show y+t⁻¹*g ≤ t⁻¹*c.P from hy')
    rwa [mul_add,mul_inv_cancel_left₀ ht.ne'] at h
  have hl : land U g (t*y) = V*land W (t⁻¹*g) y := by
    have h := land_scale W ht y (t⁻¹*g)
    unfold W at h
    rwa [smul_inv_smul₀ ht.ne',mul_inv_cancel_left₀ ht.ne',ht'] at h
  have hn := normal_unit hz
  refine ⟨t*y,t • normal Z,mul_nonneg ht.le hy,hx,hn.toBody.scale ht,
    by rw [area_scale ht,hn.unit,mul_one,ht'],?_⟩
  intro α j hj he
  have h₁ : (D.phaseTwist α).eigen W j ≤ V*(c.phaseTwist α).eigen U j := by
    have h := (c.phaseTwist α).scale (inv_pos.mpr ht) (c.phase_open ho α) j
    rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos ht),ht'] at h
    exact h
  have h₂ : V*Dirichlet.eigen (t • normal Z) j = area Z*Dirichlet.eigen Z j := by
    rw [← ht',Dirichlet.scale hn.toBody ht]
    exact Endpoint.S.value_normal hz hj
  rw [h₂]
  refine (hs α j hj (h₁.trans he)).trans ((mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 1-(1-area Z)/9 by linarith only [hz.pos])).trans ?_)
  rw [← mul_assoc,hl]
  refine mul_le_mul_of_nonneg_right ?_ (((c.phaseTwist α).compact (c.phase_open ho α)).nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hh hv'.le]

lemma normalize (hx : Body U) (hv : 0 < V) :
    ∃ Y, Body Y ∧ area Y = V ∧ ∀ j, 1 ≤ j → V*Dirichlet.eigen Y j = area U*Dirichlet.eigen U j := by
  let t := Real.sqrt V
  have ht : 0 < t := Real.sqrt_pos.mpr hv
  have ht' : t^2 = V := Real.sq_sqrt hv.le
  have hn := normal_unit hx
  refine ⟨t • normal U,hn.toBody.scale ht,by rw [area_scale ht,hn.unit,mul_one,ht'],?_⟩
  intro j hj
  rw [← ht',Dirichlet.scale hn.toBody ht]
  exact Endpoint.S.value_normal hx hj

lemma enlarge (hv : 0 < V) (hm : 0 < land U g x)
    (he : E < F) (hp : Budget V F c.P g) :
    ∃ L, V < L ∧ L ≤ V+land U g x/90 ∧ L*(E/V) < F ∧ Budget L F c.P g := by
  have hh : V < V+land U g x/90 := lt_add_of_pos_right _ (by positivity)
  have he' : V*(E/V) < F := by rwa [mul_div_cancel₀ _ hv.ne']
  have hc : Continuous (fun r : ℝ => r*(E/V)) := by fun_prop
  have hs : Continuous (fun r : ℝ => Real.sqrt r*Real.sqrt (need F)+(arcs F:ℝ)*g) := by
    fun_prop
  apply Eventually.exists (f := 𝓝[>] V)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hh),
    hc.continuousWithinAt.eventually (gt_mem_nhds he'),
    hs.continuousWithinAt.eventually (gt_mem_nhds hp.2)] with L hL hL' he'' hp'
  exact ⟨hL,(show L < V+land U g x/90 from hL').le,he'',hp.1,hp'⟩

theorem phase (ho : c.Opened U) (hv : area (c.slit U 0) = V)
    (hF : 18 ≤ F) (he : E < F) (hp : Budget V F c.P g) (hx : Light U c.P g x) :
    ∃ Y, Body Y ∧ area Y = V ∧
      ∀ (α : Phase) j, 1 ≤ j → V*(c.phaseTwist α).eigen U j ≤ E →
        V*Dirichlet.eigen Y j ≤ (V-land U g x/10)*(c.phaseTwist α).eigen U j := by
  have hv' : 0 < V := hv ▸ ho.base.pos
  rcases (show 0 ≤ land U g x from measureReal_nonneg).eq_or_lt with hm|hm
  · have hh : area (c.slit U 0)*need F ≤ c.P^2 := by
      refine (Real.sqrt_le_iff.mp ?_).2
      rw [hv,Real.sqrt_mul hv'.le]
      exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.1.le)).trans hp.2.le
    obtain ⟨X,hX,ha,h⟩ := Quota.phase_planar c ho hF hh
    refine ⟨X,hX,ha.trans hv,?_⟩
    intro α j hj hj'
    rw [← hm,zero_div,sub_zero]
    exact mul_le_mul_of_nonneg_left (h α j hj (by rw [hv]; exact hj'.trans he.le)).1 hv'.le
  obtain ⟨L,hL,h₀,h₁,h₂⟩ := enlarge c hv' hm he hp
  obtain ⟨W,hw,hi,hL',ha'⟩ := c.add_band ho (hv.trans_lt hL)
  have hp' : Budget (area (c.slit W 0)) F c.P g :=
    ⟨hp.1,lt_of_le_of_lt (add_le_add_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hL') (Real.sqrt_nonneg _)) _) h₂.2⟩
  obtain ⟨y,Z,hy,hy',hz,ha,hh⟩ := across c hw rfl ha' hF hp'
  have hy₀ : land U g x ≤ land W g y := by
    refine (hx.minimal y hy hy').trans ?_
    have hs : W ∩ strip y (y+g) ⊆ c.slit W 0 := by
      rintro z ⟨hz,hz'⟩
      refine ⟨hz,?_⟩
      rw [zero_add]
      exact ⟨hy.trans_lt hz'.1,hz'.2.trans_le hy'⟩
    exact measureReal_mono (inter_subset_inter hi Subset.rfl) (measure_ne_top_of_subset hs hw.base.finite)
  obtain ⟨Y,hy,hy',hn⟩ := normalize hz hv'
  refine ⟨Y,hy,hy',?_⟩
  intro α j hj hj'
  have hα := c.phase_open hw α
  have hl := (c.phaseTwist α).antitone (c.phase_open ho α) hi j
  have hpos := ((c.phaseTwist α).compact hα).nonneg j
  have ht : (c.phaseTwist α).eigen W j ≤ E/V := by
    apply hl.trans
    rwa [le_div_iff₀ hv',mul_comm]
  have hw' : area (c.slit W 0)*(c.phaseTwist α).eigen W j ≤ F :=
    (mul_le_mul hL' ht hpos (hv'.trans hL).le).trans h₁.le
  rw [hn j hj,ha]
  refine (hh α j hj hw').trans ((mul_le_mul_of_nonneg_right ?_ hpos).trans
    (mul_le_mul_of_nonneg_left hl ?_))
  · linarith only [hy₀,hL',h₀]
  · have hu := (land_le c ho hx).trans hv.le
    linarith only [hu,hv']

end FlatContainers.Plane.Roll.Pareto
#print axioms FlatContainers.Plane.Roll.Pareto.wide_unit
#print axioms FlatContainers.Plane.Roll.Pareto.across
#print axioms FlatContainers.Plane.Roll.Pareto.phase
