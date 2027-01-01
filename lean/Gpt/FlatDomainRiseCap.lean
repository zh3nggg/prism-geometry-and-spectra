import Gpt.FlatDomainRisePrices

/-!
Physical comparison after rescaling. Strict improvement through
every index up to n is available whenever the normalized terminal
price exceeds the new threshold.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes.Cap
open Real MeasureTheory Set Filter Variational Sob Metric Riesz
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

lemma enough (hn : 1 ≤ n) : 18 ≤ toll n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h,high_lower n]

theorem cheaper (hu : Body U) (hn : 1 ≤ n) (hl : toll n < area U*eigen U n) :
    ∃ Y, Body Y ∧ area Y = area U ∧ area Y*eigen Y n < toll n ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i < eigen U i := by
  let t := Real.sqrt (area U)
  have ht : 0 < t := Real.sqrt_pos.mpr hu.pos
  have he : t^2 = area U := Real.sq_sqrt hu.pos.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < toll n := by linarith only [high_lower n,hn']
  have hU : 0 < eigen U n := Endpoint.S.positive hu hn
  let s := Real.sqrt (eigen U n/toll n)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hU hp)
  have hsq : s^2*toll n = eigen U n := by
    unfold s
    rw [Real.sq_sqrt (div_pos hU hp).le,div_mul_cancel₀ _ hp.ne']
  have hb : toll n ≤ eigen (s • U) n :=
    le_of_mul_le_mul_left ((hsq.trans (scale hu hs n).symm).le) (sq_pos_of_pos hs)
  have hst : 1 < t^2*s^2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [one_mul,mul_assoc,hsq,he]
    exact hl
  obtain ⟨X,hx,_,hb,hc⟩ := reference (hu.scale hs) hn hb
  have ha : area (t • X) = area U := by
    rw [area_scale ht,he,hx.unit,mul_one]
  refine ⟨_,hx.toBody.scale ht,ha,?_,?_⟩
  · rw [ha,← he,scale hx.toBody ht]
    exact hb
  · intro i hi hin
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    rw [scale hx.toBody ht]
    apply (hc i hi hin).trans_lt
    apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
    rw [scale hu hs]
    have hi' : 0 < eigen U i := Endpoint.S.positive hu hi
    linarith only [mul_lt_mul_of_pos_right hst hi']

theorem cap (hu : Body U) (hn : 1 ≤ n) :
    ∃ Y, Body Y ∧ area Y = area U ∧ area Y*eigen Y n ≤ toll n ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i ∧
        (toll n < area U*eigen U n → eigen Y i < eigen U i) := by
  rcases le_or_gt (area U*eigen U n) (toll n) with hh|hh
  · exact ⟨U,hu,rfl,hh,fun _ _ _ => ⟨le_rfl,fun h => (hh.not_gt h).elim⟩⟩
  obtain ⟨Y,hy,ha,hb,hc⟩ := cheaper hu hn hh
  exact ⟨Y,hy,ha,hb.le,fun i hi hin => ⟨(hc i hi hin).le,fun _ => hc i hi hin⟩⟩

end FlatContainers.Plane.Dirichlet.TwoShapes.Cap
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.cheaper
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.cap
end


/-!
Insert the new cap into the closed window comparison. For probes
above the window monotonicity at the capped terminal level gives
a strict comparison, even if the lift misses a fibre.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Sharper

open Real MeasureTheory Set Sections Slices Dirichlet Envelope Pareto Front Quota
open Dirichlet.TwoShapes.Cap
open scoped ENNReal NNReal Topology Pointwise

variable {U W Y B : Region} {b V E : ℝ} {n : ℕ} (c : Deck) {J : Set Probe} {v : Front.Profile}

lemma amounts (n : ℕ) : room (toll n) = Footprint.allowance (slots n) ∧
    need (toll n) = Footprint.allowance (slots n) := by
  have he : toll n / 12 = slots n := by unfold toll; ring
  simp [room,need,Footprint.quota,arcs,he]

theorem numerical (hn : 1 ≤ n) : need (toll n) < 21*n := by
  have h : 5*slots n ≤ 21*n := by unfold slots; omega
  apply (need_lt (enough hn)).trans_le
  have he : toll n / 12 = slots n := by unfold toll; ring
  simp only [fee,arcs,he,Nat.ceil_natCast]
  exact_mod_cast h

theorem planar (hu : Body U) (hn : 1 ≤ n) :
    ∃ W ∈ competitors (area U) (box (area U) (toll n)), area W*eigen W n ≤ toll n ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen W i ≤ eigen U i ∧
        (toll n < area U*eigen U n → eigen W i < eigen U i) := by
  obtain ⟨X,hx,ha,hb,hc⟩ := Dirichlet.TwoShapes.Cap.cap hu hn
  obtain ⟨W,hw,he,hs,h⟩ := Quota.planar hx hn hb
  rw [ha] at hs
  refine ⟨W,⟨hw,he.trans ha,hs⟩,?_,fun i hi hin => ⟨(h i hi hin).trans (hc i hi hin).1,
    fun ht => (h i hi hin).trans_lt ((hc i hi hin).2 ht)⟩⟩
  rw [he]
  exact (mul_le_mul_of_nonneg_left (h n hn le_rfl) hx.pos.le).trans hb

theorem bundle (hu : Aperture.qualifies c V U) (hn : 1 ≤ n)
    (hp : V*need (toll n) ≤ c.P^2) :
    ∃ W ∈ competitors V (box V (toll n)), V*eigen W n ≤ toll n ∧ ∀ q : Probe, q.order ≤ n →
      plane W q ≤ cylinder c U q ∧
      (c.Across U ∨ toll n < V*cylinder c U q → plane W q < cylinder c U q) := by
  obtain ⟨Y,hy,ha,_,h⟩ := Quota.bundle_window c hu.1 (enough hn) (by rwa [hu.2])
  obtain ⟨W,hw,he,hh⟩ := planar hy hn
  have hy' := ha.trans hu.2
  rw [hw.2.1,hy'] at he
  rw [hy'] at hw
  refine ⟨W,hw,he,?_⟩
  intro q hq
  have hq' : 1 ≤ q.order := Nat.succ_pos _
  rcases le_or_gt (V*cylinder c U q) (toll n) with ht|ht
  · have hb := h q.d q.hd q.α q.j q.hj (by rw [hu.2]; exact ht)
    rw [Dirichlet.Vector.repeated hy q.hd q.hj] at hb
    have hc := (hh q.order hq' hq).1
    exact ⟨hc.trans hb.1,fun hx => hc.trans_lt (hb.2 (hx.resolve_right ht.not_gt))⟩
  · have hv : 0 < V := hu.2 ▸ hu.1.base.pos
    have hs : plane W q < cylinder c U q := by
      apply lt_of_mul_lt_mul_left _ hv.le
      exact (mul_le_mul_of_nonneg_left (ordered hw.1 hq) hv.le).trans_lt (he.trans_lt ht)
    exact ⟨hs.le,fun _ => hs⟩

universe u

theorem all_orders (hu : Aperture.qualifies c V U) (hn : 1 ≤ n)
    (hp : V*need (toll n) ≤ c.P^2) :
    ∃ W ∈ competitors V (box V (toll n)), V*eigen W n ≤ toll n ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → i ≤ r*n →
          Dirichlet.Vector.level r W i ≤ (Holonomy.model c R h).level U i ∧
            (c.Across U → Dirichlet.Vector.level r W i < (Holonomy.model c R h).level U i) := by
  obtain ⟨W,hw,he,hh⟩ := bundle c hu hn hp
  refine ⟨W,hw,he,?_⟩
  intro X _ _ _ R r h hr i hi hin
  rw [Dirichlet.Vector.repeated hw.1 hr hi]
  have hl := hh (Probe.operator R h hr hi) ((Dirichlet.Vector.index_iff hr hi).mpr hin)
  exact ⟨hl.1,fun ha => hl.2 (Or.inl ha)⟩

end FlatContainers.Plane.Roll.Sharper
#print axioms FlatContainers.Plane.Roll.Sharper.amounts
#print axioms FlatContainers.Plane.Roll.Sharper.numerical
#print axioms FlatContainers.Plane.Roll.Sharper.planar
#print axioms FlatContainers.Plane.Roll.Sharper.bundle
#print axioms FlatContainers.Plane.Roll.Sharper.all_orders
end


/-!
A prefix bound on the probes suffices here. No price bound appears
in the definition of the recorded profiles. The equality concerns
the entire sequence at every unitary, including all untested levels.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Sharper

open Real MeasureTheory Set Sections Slices Dirichlet Envelope Pareto Front Quota
open Dirichlet.TwoShapes.Cap
open scoped ENNReal NNReal Topology Pointwise

variable {U W Y B : Region} {b V E : ℝ} {n : ℕ} (c : Deck) {J : Set Probe} {v : Front.Profile}

def free (S : Set Region) (M : Region → Front.Profile) (J : Set Probe) : Set Front.Profile :=
  {v | ¬below S M J v ∧ ∃ U ∈ S, M U = v}

lemma minimal (hy : Y ∈ competitors V univ)
    (hj : ∀ q ∈ J, q.order ≤ n) (hm : ¬below (competitors V univ) plane J (plane Y)) :
    Endpoint.Minimal Y n := by
  intro X hx ha h
  exact hm ⟨X,⟨hx,ha.trans hy.2.1,subset_univ _⟩,
    fun q hq => h q.order (Nat.succ_pos _) (hj q hq)⟩

lemma cap_minimal (hy : Y ∈ competitors V univ) (hn : 1 ≤ n) (hm : Endpoint.Minimal Y n) :
    area Y*eigen Y n ≤ toll n := by
  by_contra! h
  obtain ⟨X,hx,ha,_,he⟩ := Dirichlet.TwoShapes.Cap.cheaper hy.1 hn h
  exact hm X hx ha he

lemma prices (hv : 0 < V) (hn : 1 ≤ n) (hj : ∀ q ∈ J, q.order ≤ n)
    (hy : Y ∈ competitors V univ) (hm : Endpoint.Minimal Y n) :
    tested V (toll n) J (plane Y) := by
  refine Or.inl ⟨enough hn,fun q hq => ?_⟩
  have hh := cap_minimal hy hn hm
  rw [hy.2.1] at hh
  exact (mul_le_mul_of_nonneg_left (ordered hy.1 (hj q hq)) hv.le).trans hh

lemma pack_below (hn : 1 ≤ n) (hj : ∀ q ∈ J, q.order ≤ n)
    (hb : box V (toll n) ⊆ B) (h : below (competitors V univ) plane J v) :
    below (competitors V B) plane J v := by
  obtain ⟨Y,hy,hh⟩ := h
  obtain ⟨W,hw,_,he⟩ := planar hy.1 hn
  rw [hy.2.1] at hw
  exact ⟨W,⟨hw.1,hw.2.1,hw.2.2.trans hb⟩,fun q hq =>
    (he q.order (Nat.succ_pos _) (hj q hq)).1.trans_lt (hh q hq)⟩

theorem slit_minimal (hv : 0 < V) (hn : 1 ≤ n) (hj : ∀ q ∈ J, q.order ≤ n)
    (hp : V*need (toll n) ≤ c.P^2) (hu : Aperture.qualifies c V U)
    (hm : Pareto.Minimal c V U J) :
    ∃ b ∈ Icc 0 c.P, (∀ y, (b,y) ∉ U) ∧ c.slit U b ∈ competitors V univ ∧
      plane (c.slit U b) = cylinder c U ∧ Endpoint.Minimal (c.slit U b) n ∧
      V*eigen (c.slit U b) n ≤ toll n ∧ Slim.Limit (c.slit U b) n (toll n) := by
  have ht : ∃ b ∈ Icc 0 c.P, ∀ y, (b,y) ∉ U := by
    by_contra! h
    obtain ⟨Y,hy,_,hh⟩ := bundle c hu hn hp
    obtain ⟨hw,he⟩ := embed c hv hp hy
    exact hm ⟨_,hw,fun q hq => by
      change cylinder c (c.repeatSet Y) q < _
      rw [he]
      exact (hh q (hj q hq)).2 (Or.inl h)⟩
  obtain ⟨b,hb,hz⟩ := ht
  obtain ⟨hy,he⟩ := slit c hu hb hz
  have hh : ¬below (competitors V univ) plane J (plane (c.slit U b)) := by
    intro h
    obtain ⟨W,hw,hh⟩ := pack_below hn hj (Subset.rfl : box V (toll n) ⊆ _) h
    obtain ⟨hw',he'⟩ := embed c hv hp hw
    rw [he] at hh
    exact hm ⟨_,hw',fun q hq => by
      change cylinder c (c.repeatSet W) q < _
      rw [he']
      exact hh q hq⟩
  have ha := minimal hy hj hh
  have hc := cap_minimal hy hn ha
  have hs := Slim.size_window hy.1 hn ha hc
  rw [hy.2.1] at hc
  exact ⟨b,hb,hz,hy,he,ha,hc,hs⟩

lemma plane_front (hv : 0 < V) (hn : 1 ≤ n) (hj : ∀ q ∈ J, q.order ≤ n)
    (hb : box V (toll n) ⊆ B) :
    free (competitors V B) plane J = flat V (toll n) J B := by
  ext w
  refine ⟨?_,fun h => h.2⟩
  rintro ⟨hm,Y,hy,rfl⟩
  have hy' : Y ∈ competitors V univ := ⟨hy.1,hy.2.1,subset_univ _⟩
  have hx := minimal hy' hj (mt (pack_below hn hj hb) hm)
  exact ⟨prices hv hn hj hy' hx,hm,Y,hy,rfl⟩

lemma cylinder_front (hv : 0 < V) (hn : 1 ≤ n) (hj : ∀ q ∈ J, q.order ≤ n)
    (hp : V*need (toll n) ≤ c.P^2) :
    free {U | Aperture.qualifies c V U} (cylinder c) J = rolled c V (toll n) J := by
  ext w
  refine ⟨?_,fun h => h.2⟩
  rintro ⟨hm,U,hu,rfl⟩
  obtain ⟨_,_,_,hy,he,ha,_⟩ := slit_minimal c hv hn hj hp hu hm
  exact ⟨he ▸ prices hv hn hj hy ha,hm,U,hu,rfl⟩

theorem full_profiles (hv : 0 < V) (hn : 1 ≤ n) (hj : J.Nonempty)
    (hr : ∀ q ∈ J, q.order ≤ n) (hp : V*need (toll n) ≤ c.P^2) :
    free {U | Aperture.qualifies c V U} (cylinder c) J =
      free (competitors V univ) plane J ∧
    free {U | Aperture.qualifies c V U} (cylinder c) J =
      free (competitors V (box V (toll n))) plane J := by
  rw [cylinder_front c hv hn hr hp,plane_front hv hn hr (subset_univ _),
    plane_front hv hn hr Subset.rfl]
  exact Front.equal c hv hj hp

end FlatContainers.Plane.Roll.Sharper
#print axioms FlatContainers.Plane.Roll.Sharper.slit_minimal
#print axioms FlatContainers.Plane.Roll.Sharper.full_profiles
end


/-!
Expose the specific component counts for the two settings of
Front.structural. The first count includes the edge of the
window, the second is the prescribed unrestricted prefix.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Sharper

open Real MeasureTheory Set Sections Slices Dirichlet Envelope Pareto Front Quota
open Dirichlet.TwoShapes.Cap
open scoped ENNReal NNReal Topology Pointwise

variable {U W Y B : Region} {b V E : ℝ} {n : ℕ} (c : Deck) {J : Set Probe} {v : Front.Profile}

def lastIndex (Y : Region) (E : ℝ) :=
  (Dirichlet.finite_below Dirichlet.compactness).count Y (E/area Y)

lemma original (hv : 0 < V) (hj : J.Nonempty) (hp : V*need E ≤ c.P^2)
    (hu : Aperture.qualifies c V U) (ht : tested V E J (cylinder c U))
    (hm : Pareto.Minimal c V U J) :
    ∃ b ∈ Icc 0 c.P, (∀ y, (b,y) ∉ U) ∧ c.slit U b ∈ competitors V univ ∧
      plane (c.slit U b) = cylinder c U ∧
      ¬below (competitors V univ) plane J (plane (c.slit U b)) := by
  obtain ⟨b,hb,hz⟩ := Front.opened c hv hp hu ht hm
  obtain ⟨hy,he⟩ := Front.slit c hu hb hz
  refine ⟨b,hb,hz,hy,he,?_⟩
  rw [he]
  exact fun h => hm ((lower_cylinder c hv hp ht).mpr ((lower_square hv hj ht).mp h))

theorem exact_count (hv : 0 < V) (hj : J.Nonempty) (hp : V*need E ≤ c.P^2)
    (hu : Aperture.qualifies c V U) (hE : 18 ≤ E)
    (ht : ∀ q ∈ J, V*q.level c U ≤ E) (hm : Pareto.Minimal c V U J) :
    ∃ b ∈ Icc 0 c.P, (∀ y, (b,y) ∉ U) ∧ c.slit U b ∈ competitors V univ ∧
      plane (c.slit U b) = cylinder c U ∧
      Slim.Limit (c.slit U b) (lastIndex (c.slit U b) E) E := by
  obtain ⟨b,hb,hz,hy,he,hh⟩ := original c hv hj hp hu (Or.inl ⟨hE,ht⟩) hm
  let D := Dirichlet.finite_below Dirichlet.compactness
  have hc : ∀ q ∈ J, q.order ≤ lastIndex (c.slit U b) E := by
    intro q hq
    refine (D.counts hy.1 (show 1 ≤ q.order from Nat.succ_pos _)).mpr ?_
    rw [le_div_iff₀ hy.1.pos,mul_comm,hy.2.1]
    change V*plane (c.slit U b) q ≤ E
    rw [he]
    exact ht q hq
  obtain ⟨q,hq⟩ := hj
  have hn := (show 1 ≤ q.order from Nat.succ_pos _).trans (hc q hq)
  refine ⟨b,hb,hz,hy,he,Slim.size_window hy.1 hn (minimal hy hc hh) ?_⟩
  rw [mul_comm,← le_div_iff₀ hy.1.pos]
  exact (D.counts hy.1 hn).mp le_rfl

theorem exact_prefix (hv : 0 < V) (hj : J.Nonempty) (hn : 1 ≤ n)
    (hp : V*need (TwoShapes.high n) ≤ c.P^2)
    (hu : Aperture.qualifies c V U) (ht : ∀ q ∈ J, q.j ≤ q.d*n)
    (hm : Pareto.Minimal c V U J) :
    ∃ b ∈ Icc 0 c.P, (∀ y, (b,y) ∉ U) ∧ c.slit U b ∈ competitors V univ ∧
      plane (c.slit U b) = cylinder c U ∧ Slim.Limit (c.slit U b) n (TwoShapes.high n) := by
  obtain ⟨b,hb,hz,hy,he,hh⟩ := original c hv hj hp hu (Or.inr ⟨n,hn,rfl,ht⟩) hm
  have hc : ∀ q ∈ J, q.order ≤ n :=
    fun q hq => (Dirichlet.Vector.index_iff q.hd q.hj).mpr (ht q hq)
  have ha := minimal hy hc hh
  refine ⟨b,hb,hz,hy,he,Slim.size_window hy.1 hn ha ?_⟩
  by_contra! h
  obtain ⟨X,hx,hx',_,hx''⟩ := TwoShapes.cheaper hy.1 hn h
  exact ha X hx hx' hx''

end FlatContainers.Plane.Roll.Sharper
#print axioms FlatContainers.Plane.Roll.Sharper.exact_count
#print axioms FlatContainers.Plane.Roll.Sharper.exact_prefix
end

