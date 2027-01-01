import Gpt.FlatDomainCylGain
import Gpt.FlatDomainCylGap
import Gpt.FlatDomainRectEntry

/-!
Comparison in a full spectral window, with a single planar replacement
of the original area. If the vertical projection is full, every entry
admits strict simultaneous improvement.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
open Slices
variable (c : Deck) {U : Region} {n : ℕ} {E : ℝ}

lemma stretch_across {s : ℝ} (hs : 0 < s) (ha : c.Across U) :
    (c.stretch hs).Across (s • U) := by
  intro x hx
  obtain ⟨y,hy⟩ := ha (s⁻¹*x)
    ⟨mul_nonneg (inv_nonneg.mpr hs.le) hx.1,(inv_mul_le_iff₀ hs).mpr hx.2⟩
  exact ⟨s*y,_,hy,by simp [Prod.smul_mk,hs.ne']⟩

lemma phase_unit (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (hE : 12 < E) (hp : price E ≤ c.P^2) :
    ∃ V, UnitArea V ∧ ∀ (α : Phase) j, 1 ≤ j → (c.phaseTwist α).eigen U j ≤ E →
      Dirichlet.eigen V j ≤ (c.phaseTwist α).eigen U j ∧
        (c.Across U → Dirichlet.eigen V j < (c.phaseTwist α).eigen U j) := by
  have hlow (α : Phase) (j : ℕ) (hj : 1 ≤ j) :
      16 < (c.phaseTwist α).eigen U j := by
    have hh := (c.phaseTwist α).threshold (c.phase_open ho α) hj hE
      (by change 247*area (c.slit U 0)*E/396 ≤ c.P^2
          rw [hu.unit,mul_one]; exact hp)
    change 16 < area (c.slit U 0)*(c.phaseTwist α).eigen U j at hh
    rwa [hu.unit,one_mul] at hh
  by_cases ha : c.Across U
  · rcases le_or_gt 16 E with he|he
    · obtain ⟨d⟩ := c.width_exists ho ha
      obtain ⟨p,hp',t,ht⟩ := capped_common (d.family hu) he (by rw [d.period hu]; exact hp)
      obtain ⟨b,hb,hz⟩ := find_seam d p hu ht
      let V := c.slit (kept d p t) b
      have hv : Body V := c.valid (kept_body d p ho hu ht) hb
      have hv' : area V < 1 := by
        unfold V
        rw [kept_area d p ho hu t hb]
        exact sub_lt_self _ ht.removed
      refine ⟨normal V,normal_unit hv,?_⟩
      intro α j hj hj'
      have h : area V * Dirichlet.eigen V j ≤
          (1-(1-area V)/100)*(c.phaseTwist α).eigen U j :=
        (c.phaseTwist α).gain_at (c.phase_open ho α) hu d p hp' ht hb hz hj hj'
      have hpos : 0 < (c.phaseTwist α).eigen U j :=
        lt_trans (by norm_num) (hlow α j hj)
      have hi : Dirichlet.eigen (normal V) j < (c.phaseTwist α).eigen U j := by
        have hscale : Dirichlet.eigen (normal V) j = area V*Dirichlet.eigen V j :=
          Endpoint.S.value_normal hv hj
        rw [hscale]
        exact h.trans_lt (mul_lt_of_lt_one_left hpos
          (sub_lt_self _ (div_pos (sub_pos.mpr hv') (by norm_num))))
      exact ⟨hi.le,fun _ => hi⟩
    · exact ⟨_,hu,fun α j hj he' => ((hlow α j hj).not_ge (he'.trans he.le)).elim⟩
  · have hh := ha
    unfold Across at ha
    push Not at ha
    obtain ⟨b,hb,hz⟩ := ha
    refine ⟨_,⟨c.valid ho hb,(c.area_slit ho.opens.measurableSet ho.per hb).trans hu.unit⟩,?_⟩
    exact fun α j _ _ => ⟨(c.phaseTwist α).gap_bound (c.phase_open ho α) hb hz j,
      fun h => (hh h).elim⟩

theorem phase_planar (ho : c.Opened U) (hE : 12 < E)
    (hp : 247*area (c.slit U 0)*E/396 ≤ c.P^2) :
    ∃ V, Body V ∧ area V = area (c.slit U 0) ∧ ∀ (α : Phase) j, 1 ≤ j →
      area (c.slit U 0) * (c.phaseTwist α).eigen U j ≤ E →
      Dirichlet.eigen V j ≤ (c.phaseTwist α).eigen U j ∧
      (c.Across U → Dirichlet.eigen V j < (c.phaseTwist α).eigen U j) := by
  let t := Real.sqrt (area (c.slit U 0))
  have ht : 0 < t := Real.sqrt_pos.mpr ho.base.pos
  have ht' : t^2 = area (c.slit U 0) := Real.sq_sqrt ho.base.pos.le
  let D := c.stretch (inv_pos.mpr ht)
  let W := t⁻¹ • U
  have hw : D.Opened W := c.stretch_open (inv_pos.mpr ht) ho
  have ha : UnitArea (D.slit W 0) := by
    unfold D W
    rw [c.slit_scale]
    exact normal_unit ho.base
  have hj (α : Phase) (i : ℕ) :
      (D.phaseTwist α).eigen W i ≤ t^2 * (c.phaseTwist α).eigen U i := by
    have h := (c.phaseTwist α).scale (inv_pos.mpr ht) (c.phase_open ho α) i
    rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos ht)] at h
    exact h
  have hp' : Slices.price E ≤ D.P^2 := by
    change 247*E/396 ≤ (t⁻¹*c.P)^2
    rw [mul_pow,inv_pow,le_inv_mul_iff₀ (sq_pos_of_pos ht),ht']
    linarith only [hp]
  obtain ⟨X,hx,h⟩ := D.phase_unit hw ha hE hp'
  refine ⟨_,hx.toBody.scale ht,by rw [area_scale ht,hx.unit,mul_one,ht'],?_⟩
  intro α i hi hin
  have hl := h α i hi ((hj α i).trans (by rwa [ht']))
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    rw [Dirichlet.scale hx.toBody ht]
    exact hl.1.trans (hj α i)
  · intro hm
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    rw [Dirichlet.scale hx.toBody ht]
    exact (hl.2 (c.stretch_across (inv_pos.mpr ht) hm)).trans_le (hj α i)


theorem phase_window (ho : c.Opened U) (hE : 12 < E)
    (hp : 247*area (c.slit U 0)*E/396 ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (c.slit U 0)*E/396)) ∧ ∀ (α : Phase) j, 1 ≤ j →
      area (c.slit U 0) * (c.phaseTwist α).eigen U j ≤ E →
      Dirichlet.eigen Y j ≤ (c.phaseTwist α).eigen U j ∧
        (c.Across U → Dirichlet.eigen Y j < (c.phaseTwist α).eigen U j) := by
  obtain ⟨V,hv,ha,h⟩ := c.phase_planar ho hE hp
  let D := Dirichlet.finite_below Dirichlet.compactness
  let n := D.count V (E/area V)
  have hc (α : Phase) (j : ℕ) (hj : 1 ≤ j)
      (he : area (c.slit U 0)*(c.phaseTwist α).eigen U j ≤ E) : j ≤ n := by
    refine (D.counts hv hj).mpr ((h α j hj he).1.trans ?_)
    rw [le_div_iff₀ hv.pos,mul_comm,ha]
    exact he
  rcases Nat.eq_zero_or_pos n with hz|hn
  · let t := Real.sqrt (area (c.slit U 0))
    have ht : 0 < t := Real.sqrt_pos.mpr ho.base.pos
    refine ⟨_,unit_square.toBody.scale ht,?_,?_,?_⟩
    · rw [area_scale ht,unit_square.unit,mul_one,Real.sq_sqrt ho.base.pos.le]
    · refine (scale_square (Subset.rfl : square 1 ⊆ square 1) ht).trans (Endpoint.expand ?_)
      rw [mul_one]
      exact Real.sqrt_le_sqrt (by linarith only [ho.base.pos,mul_lt_mul_of_pos_left hE ho.base.pos])
    · intro α j hj he
      exact ((hj.trans (hc α j hj he)).not_gt (by rw [hz]; exact Nat.zero_lt_one)).elim
  have he : area V*Dirichlet.eigen V n ≤ E := by
    rw [mul_comm,← le_div_iff₀ hv.pos]
    exact (D.counts hv hn).mp le_rfl
  obtain ⟨Y,hy,hy',hs,hle⟩ := Endpoint.exact_window hv hn he
  rw [ha] at hs
  refine ⟨Y,hy,hy'.trans ha,hs,?_⟩
  intro α j hj he'
  have hl := hle j hj (hc α j hj he')
  exact ⟨hl.trans (h α j hj he').1,fun b => hl.trans_lt ((h α j hj he').2 b)⟩

open Dirichlet.TwoShapes

lemma cap (hu : Body U) (hn : 1 ≤ n) :
    ∃ V, Body V ∧ area V = area U ∧ area V*Dirichlet.eigen V n ≤ high n ∧
      ∀ i, 1 ≤ i → i ≤ n → Dirichlet.eigen V i ≤ Dirichlet.eigen U i := by
  rcases le_or_gt (area U*Dirichlet.eigen U n) (high n) with hh|hh
  · exact ⟨U,hu,rfl,hh,fun _ _ _ => le_rfl⟩
  obtain ⟨V,hv,hv',hb,h⟩ := TwoShapes.cheaper hu hn hh
  exact ⟨V,hv,hv',hb.le,fun i hi hin => (h i hi hin).le⟩

theorem phase_all (ho : c.Opened U) (hn : 1 ≤ n)
    (hp : 247*area (c.slit U 0)*high n/396 ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (c.slit U 0)*high n/396)) ∧ ∀ (α : Phase) j, 1 ≤ j → j ≤ n →
      Dirichlet.eigen Y j ≤ (c.phaseTwist α).eigen U j ∧
      (c.Across U → Dirichlet.eigen Y j < (c.phaseTwist α).eigen U j) := by
  have hg : 12 < high n := by
    have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold high
    nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left h₁ (sq_nonneg π)]
  obtain ⟨V,hv,ha,h⟩ := c.phase_planar ho hg hp
  obtain ⟨X,hx,hx',hb,hc⟩ := cap hv hn
  obtain ⟨Y,hy,hy',hs,hl⟩ := Endpoint.exact_window hx hn hb
  have he := hx'.trans ha
  rw [he] at hs
  refine ⟨Y,hy,hy'.trans he,hs,?_⟩
  intro α i hi hin
  have hu := hl i hi hin
  rcases le_or_gt (area (c.slit U 0)*(c.phaseTwist α).eigen U i) (high n) with hh|hh
  · have hp' := hu.trans (hc i hi hin)
    exact ⟨hp'.trans (h α i hi hh).1,fun b => hp'.trans_lt ((h α i hi hh).2 b)⟩
  · have hh' : Dirichlet.eigen X i < (c.phaseTwist α).eigen U i := by
      apply lt_of_mul_lt_mul_left _ hx.pos.le
      refine (mul_le_mul_of_nonneg_left (Dirichlet.ordered hx hin) hx.pos.le).trans_lt
        (hb.trans_lt ?_)
      rwa [he]
    exact ⟨hu.trans hh'.le,fun _ => hu.trans_lt hh'⟩

theorem window (ho : c.Opened U) (_hn : 1 ≤ n) (hE : 12 < E)
    (he : area (c.slit U 0) * c.eigen U n ≤ E)
    (hp : 247*area (c.slit U 0)*E/396 ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (c.slit U 0)*E/396)) ∧ ∀ j, 1 ≤ j → j ≤ n →
      Dirichlet.eigen Y j ≤ c.eigen U j ∧
      (c.Across U → Dirichlet.eigen Y j < c.eigen U j) := by
  obtain ⟨Y,hy,ha,hs,h⟩ := c.phase_window ho hE hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro j hj hjn
  exact h ⟨c.γ,c.unit⟩ j hj ((mul_le_mul_of_nonneg_left
    ((c.compact ho).ordered hjn) ho.base.pos.le).trans he)

theorem all_orders (ho : c.Opened U) (hn : 1 ≤ n)
    (hp : 247*area (c.slit U 0)*high n/396 ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (c.slit U 0)*high n/396)) ∧ ∀ j, 1 ≤ j → j ≤ n →
      Dirichlet.eigen Y j ≤ c.eigen U j ∧
      (c.Across U → Dirichlet.eigen Y j < c.eigen U j) := by
  obtain ⟨Y,hy,ha,hs,h⟩ := c.phase_all ho hn hp
  exact ⟨Y,hy,ha,hs,h ⟨c.γ,c.unit⟩⟩

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.phase_planar
#print axioms FlatContainers.Plane.Roll.Deck.phase_window
#print axioms FlatContainers.Plane.Roll.Deck.phase_all
#print axioms FlatContainers.Plane.Roll.Deck.window
#print axioms FlatContainers.Plane.Roll.Deck.all_orders
