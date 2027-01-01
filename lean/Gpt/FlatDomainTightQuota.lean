import Gpt.FlatDomainTightBase

/-!
For a fixed period the number of arcs is the relevant quantity
in the cut estimate. Keep this integer instead of replacing it
by the coarse linear upper bound from the first comparison.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Quota

open Real MeasureTheory Set Filter Sections Slices Cylinder Dirichlet Deck
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {P E F V g : ℝ} {n : ℕ}

def fee (E : ℝ) : ℝ := 5*(arcs E:ℝ)

def need (E : ℝ) : ℝ := Footprint.allowance (arcs E)

lemma identity (N : ℕ) :
    Family.Aperture.rate*(8*N) = Footprint.allowance N := by
  unfold Family.Aperture.rate Footprint.allowance Family.Aperture.improved
  ring

lemma need_nonneg (E : ℝ) : 0 ≤ need E := Slim.allowance_nonneg _

lemma need_lt (hE : 18 ≤ E) : need E < fee E :=
  Footprint.allowance_lt (arc_bounds hE).1

lemma fees (E : ℝ) : Slim.budget E ≤ fee E := by
  have hh : Footprint.quota E ≤ arcs E := Nat.floor_le_ceil _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num)

lemma need_floor (E : ℝ) : room E ≤ need E := by
  have hh : Footprint.quota E ≤ arcs E := Nat.floor_le_ceil _
  have hc := Family.Aperture.cost_pos
  unfold room need Footprint.allowance Family.Aperture.improved
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh)
    (by norm_num)) (by positivity)

lemma high_ge (hn : 1 ≤ n) : 18 ≤ TwoShapes.high n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold TwoShapes.high
  linarith only [pow_lt_pow_left₀ Real.pi_gt_three (by norm_num) (by decide : (2:ℕ) ≠ 0),
    mul_le_mul_of_nonneg_left h (sq_nonneg π)]

lemma pi_sq : π^2 < 10 := by
  linarith only [pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : (2:ℕ) ≠ 0)]

lemma unrestricted (n : ℕ) : fee (TwoShapes.high n) ≤ 25*n := by
  have h : arcs (TwoShapes.high n) ≤ 5*n := by
    refine Nat.ceil_le.mpr ?_
    unfold TwoShapes.high
    push_cast
    linarith only [mul_le_mul_of_nonneg_right pi_sq.le (Nat.cast_nonneg (α := ℝ) n)]
  unfold fee
  have ht := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at ht
  linarith only [ht]

lemma individual (hn : 1 ≤ n) : fee (Aperture.best n) ≤ 10*n := by
  have h : arcs (Aperture.best n) ≤ 2*n := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    linarith only [Aperture.ceiling hn,
      mul_le_mul_of_nonneg_right pi_sq.le (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]
  unfold fee
  have ht := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at ht
  linarith only [ht]

variable (c : Deck)

lemma phase_unit (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (hE : 18 ≤ E) (hp : need E ≤ c.P^2) :
    ∃ V, UnitArea V ∧ ∀ (α : Phase) j, 1 ≤ j → (c.phaseTwist α).eigen U j ≤ E →
      Dirichlet.eigen V j ≤ (c.phaseTwist α).eigen U j ∧
        (c.Across U → Dirichlet.eigen V j < (c.phaseTwist α).eigen U j) := by
  by_cases ha : c.Across U
  · obtain ⟨d⟩ := c.width_exists ho ha
    have hh : 1 ≤ arcs (max E 18) := by rw [max_eq_left hE]; exact (arc_bounds hE).1
    obtain ⟨p,hp'⟩ := (d.family hu).quantiles hh
    have hl : Family.Aperture.rate*(8*arcs (max E 18)) ≤ (d.family hu).length^2 := by
      rwa [d.period hu,identity,max_eq_left hE]
    obtain ⟨t,ht⟩ := Family.Aperture.exact_cut (d.family hu) p hh hl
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
      pos_of_mul_pos_right ((Aperture.positive hj).trans_le ((Aperture.lower hv hj).trans h))
        (by linarith only [hv.pos])
    have hi : Dirichlet.eigen (normal V) j < (c.phaseTwist α).eigen U j :=
      (Endpoint.S.value_normal hv hj).trans_lt (h.trans_lt (mul_lt_of_lt_one_left hpos
        (sub_lt_self _ (div_pos (sub_pos.mpr hv') (by norm_num)))))
    exact ⟨hi.le,fun _ => hi⟩
  · have hh := ha
    unfold Across at ha
    push Not at ha
    obtain ⟨b,hb,hz⟩ := ha
    refine ⟨_,⟨c.valid ho hb,(c.area_slit ho.opens.measurableSet ho.per hb).trans hu.unit⟩,?_⟩
    exact fun α j _ _ => ⟨(c.phaseTwist α).gap_bound (c.phase_open ho α) hb hz j,
      fun h => (hh h).elim⟩

end FlatContainers.Plane.Roll.Quota
#print axioms FlatContainers.Plane.Roll.Quota.unrestricted
#print axioms FlatContainers.Plane.Roll.Quota.individual
#print axioms FlatContainers.Plane.Roll.Quota.phase_unit
end


/-!
The circumference pays for the ceiling quota. The replacement
in the plane uses only the floor quota. A single set handles
every phase without knowing which ranks enter the window.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Quota

open Real MeasureTheory Set Filter Sections Slices Cylinder Dirichlet Deck
open scoped ENNReal NNReal Topology Pointwise

variable (c : Deck) {U : Region} {P E F V g : ℝ} {n : ℕ}

theorem phase_planar (ho : c.Opened U) (hE : 18 ≤ E)
    (hp : area (c.slit U 0)*need E ≤ c.P^2) :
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
  have hp' : need E ≤ D.P^2 := by
    change need E ≤ (t⁻¹*c.P)^2
    rwa [mul_pow,inv_pow,le_inv_mul_iff₀ (sq_pos_of_pos ht),ht']
  obtain ⟨X,hx,h⟩ := phase_unit D hw ha hE hp'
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


theorem phase_window (ho : c.Opened U) (hE : 18 ≤ E)
    (hp : area (c.slit U 0)*need E ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (area (c.slit U 0)*room E)) ∧ ∀ (α : Phase) j, 1 ≤ j →
      area (c.slit U 0) * (c.phaseTwist α).eigen U j ≤ E →
      Dirichlet.eigen Y j ≤ (c.phaseTwist α).eigen U j ∧
        (c.Across U → Dirichlet.eigen Y j < (c.phaseTwist α).eigen U j) := by
  obtain ⟨V,hv,ha,h⟩ := phase_planar c ho hE hp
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
      apply Real.sqrt_le_sqrt
      exact le_mul_of_one_le_right ho.base.pos.le (spare hE)
    · intro α j hj he
      exact ((hj.trans (hc α j hj he)).not_gt (by rw [hz]; exact Nat.zero_lt_one)).elim
  have he : area V*Dirichlet.eigen V n ≤ E := by
    rw [mul_comm,← le_div_iff₀ hv.pos]
    exact (D.counts hv hn).mp le_rfl
  obtain ⟨Y,hy,hy',hs,hle⟩ := planar hv hn he
  rw [ha] at hs
  refine ⟨Y,hy,hy'.trans ha,hs,?_⟩
  intro α j hj he'
  have hl := hle j hj (hc α j hj he')
  exact ⟨hl.trans (h α j hj he').1,fun b => hl.trans_lt ((h α j hj he').2 b)⟩

open Dirichlet.TwoShapes

theorem phase_all (ho : c.Opened U) (hn : 1 ≤ n)
    (hp : area (c.slit U 0)*need (high n) ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (area (c.slit U 0)*room (high n))) ∧ ∀ (α : Phase) j, 1 ≤ j → j ≤ n →
      Dirichlet.eigen Y j ≤ (c.phaseTwist α).eigen U j ∧
      (c.Across U → Dirichlet.eigen Y j < (c.phaseTwist α).eigen U j) := by
  obtain ⟨V,hv,ha,h⟩ := phase_planar c ho (high_ge hn) hp
  obtain ⟨X,hx,hx',hb,hc⟩ := Deck.cap hv hn
  obtain ⟨Y,hy,hy',hs,hl⟩ := planar hx hn hb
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

end FlatContainers.Plane.Roll.Quota
#print axioms FlatContainers.Plane.Roll.Quota.phase_window
#print axioms FlatContainers.Plane.Roll.Quota.phase_all
end


/-!
The choice of target precedes the choice of an ambient complex
Hilbert space, its finite positive rank, the unitary and the level.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Quota
open Real MeasureTheory Set Filter Sections Slices Dirichlet Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

universe u

variable (c : Deck) {U : Region} {n : ℕ} {E : ℝ}

theorem bundle_window (ho : c.Opened U) (hE : 18 ≤ E)
    (hp : area (c.slit U 0)*need E ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (area (c.slit U 0)*room E)) ∧
      ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j, 1 ≤ j →
      area (c.slit U 0) * (c.bundle a).level U j ≤ E →
      Dirichlet.Vector.level d Y j ≤ (c.bundle a).level U j ∧
        (c.Across U → Dirichlet.Vector.level d Y j < (c.bundle a).level U j) := by
  obtain ⟨Y,hy,ha,hs,h⟩ := phase_window c ho hE hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro d hd a j hj he
  obtain ⟨i,hi⟩ := (c.bundle a).row (c.periodic_bundle ho a) hd hj
  rw [Dirichlet.Vector.repeated hy hd hj]
  have hl := h (a i) (index d j) (Nat.succ_pos _) ((mul_le_mul_of_nonneg_left hi ho.base.pos.le).trans he)
  exact ⟨hl.1.trans hi,fun hm => (hl.2 hm).trans_le hi⟩

theorem bundle_all (ho : c.Opened U) (hn : 1 ≤ n)
    (hp : area (c.slit U 0)*need (TwoShapes.high n) ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (area (c.slit U 0)*room (TwoShapes.high n))) ∧
      ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j, 1 ≤ j → j ≤ d*n →
      Dirichlet.Vector.level d Y j ≤ (c.bundle a).level U j ∧
        (c.Across U → Dirichlet.Vector.level d Y j < (c.bundle a).level U j) := by
  obtain ⟨Y,hy,ha,hs,h⟩ := phase_all c ho hn hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro d hd a j hj he
  obtain ⟨i,hi⟩ := (c.bundle a).row (c.periodic_bundle ho a) hd hj
  rw [Dirichlet.Vector.repeated hy hd hj]
  have hl := h (a i) (index d j) (Nat.succ_pos _) ((Dirichlet.Vector.index_iff hd hj).mpr he)
  exact ⟨hl.1.trans hi,fun hm => (hl.2 hm).trans_le hi⟩

theorem window (ho : c.Opened U) (hE : 18 ≤ E) (hp : area (c.slit U 0)*need E ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (area (c.slit U 0)*room E)) ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → area (c.slit U 0)*(model c R h).level U i ≤ E →
          Dirichlet.Vector.level r Y i ≤ (model c R h).level U i ∧
            (c.Across U → Dirichlet.Vector.level r Y i < (model c R h).level U i) := by
  obtain ⟨Y,hy,ha,hs,hle⟩ := bundle_window c ho hE hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro X _ _ _ R r h hr
  exact hle r hr (Classical.choice (frame R h)).α

theorem all_orders (ho : c.Opened U) (hn : 1 ≤ n)
    (hp : area (c.slit U 0)*need (TwoShapes.high n) ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (area (c.slit U 0)*room (TwoShapes.high n))) ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → i ≤ r*n →
          Dirichlet.Vector.level r Y i ≤ (model c R h).level U i ∧
            (c.Across U → Dirichlet.Vector.level r Y i < (model c R h).level U i) := by
  obtain ⟨Y,hy,ha,hs,hle⟩ := bundle_all c ho hn hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro X _ _ _ R r h hr
  exact hle r hr (Classical.choice (frame R h)).α

end FlatContainers.Plane.Roll.Quota
#print axioms FlatContainers.Plane.Roll.Quota.window
#print axioms FlatContainers.Plane.Roll.Quota.all_orders
