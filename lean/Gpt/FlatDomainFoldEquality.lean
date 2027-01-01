import Gpt.FlatDomainFoldFront

/-!
The spectra of weak Pareto minimizers agree as functions on all
positive indices and all finite unitary boundary conditions. Only
the definition of minimality is restricted to the family J.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Front

open Real MeasureTheory Set Sections Slices Dirichlet Envelope Pareto
open scoped ENNReal NNReal Topology Pointwise

variable {U W Y B : Region} {b V E : ℝ} {n : ℕ} (c : Deck) {J : Set Probe} {v : Profile}

theorem flat_equal (hv : 0 < V) (hj : J.Nonempty) :
    flat V E J univ = flat V E J (box V E) := by
  ext w
  constructor
  · rintro ⟨ht,hm,Y,hy,rfl⟩
    obtain ⟨W,hw,he⟩ := (repack hj hy ht hm).2
    exact ⟨ht,mt (lower_square hv hj ht).mpr hm,W,hw,he⟩
  · rintro ⟨ht,hm,Y,hy,he⟩
    exact ⟨ht,mt (lower_square hv hj ht).mp hm,Y,⟨hy.1,hy.2.1,subset_univ _⟩,he⟩

theorem equal (hv : 0 < V) (hj : J.Nonempty) (hp : V*Quota.need E ≤ c.P^2) :
    rolled c V E J = flat V E J univ ∧ rolled c V E J = flat V E J (box V E) := by
  rw [flat_equal hv hj,and_self]
  ext w
  constructor
  · rintro ⟨ht,hm,U,hu,rfl⟩
    obtain ⟨b,hb,hz⟩ := opened c hv hp hu ht hm
    obtain ⟨hy,he⟩ := slit c hu hb hz
    have hh : cylinder c U ∈ flat V E J univ := by
      refine ⟨ht,?_,_,hy,he⟩
      exact fun h => hm ((lower_cylinder c hv hp ht).mpr ((lower_square hv hj ht).mp h))
    rwa [flat_equal hv hj] at hh
  · rintro ⟨ht,hm,Y,hy,rfl⟩
    obtain ⟨hu,he⟩ := embed c hv hp hy
    exact ⟨ht,mt (lower_cylinder c hv hp ht).mp hm,_,hu,he⟩

theorem structural (hv : 0 < V) (hj : J.Nonempty) (hp : V*Quota.need E ≤ c.P^2)
    (hu : Aperture.qualifies c V U) (ht : tested V E J (cylinder c U))
    (hm : Pareto.Minimal c V U J) :
    ∃ b ∈ Icc 0 c.P, (∀ y, (b,y) ∉ U) ∧ c.slit U b ∈ competitors V univ ∧
      plane (c.slit U b) = cylinder c U ∧
      (∃ n : ℕ, 1 ≤ n ∧ (∀ q ∈ J, q.order ≤ n) ∧ Endpoint.Minimal (c.slit U b) n ∧
        Slim.Limit (c.slit U b) n E) ∧
      ∃ W ∈ competitors V (box V E), plane W = cylinder c U := by
  obtain ⟨b,hb,hz⟩ := opened c hv hp hu ht hm
  obtain ⟨hy,he⟩ := slit c hu hb hz
  have hn : ¬below (competitors V univ) plane J (cylinder c U) := by
    intro h
    exact hm ((lower_cylinder c hv hp ht).mpr ((lower_square hv hj ht).mp h))
  rw [← he] at ht hn
  refine ⟨b,hb,hz,hy,he,?_⟩
  rw [← he]
  exact repack hj hy ht hn

theorem closed (hv : 0 < V) (hj : J.Nonempty) (hE : 18 ≤ E)
    (hp : V*Quota.need E ≤ c.P^2) (hu : Aperture.qualifies c V U)
    (he : ∀ q ∈ J, V*q.level c U ≤ E) (hm : Pareto.Minimal c V U J) :
    ∃ W ∈ competitors V (box V E), ∀ q : Probe, eigen W q.order = q.level c U := by
  obtain ⟨_,_,_,_,_,_,W,hw,hh⟩ := structural c hv hj hp hu (Or.inl ⟨hE,he⟩) hm
  exact ⟨W,hw,fun q => congrFun hh q⟩

theorem unrestricted (hv : 0 < V) (hj : J.Nonempty) (hn : 1 ≤ n)
    (hp : V*Quota.need (TwoShapes.high n) ≤ c.P^2) (hu : Aperture.qualifies c V U)
    (he : ∀ q ∈ J, q.j ≤ q.d*n) (hm : Pareto.Minimal c V U J) :
    ∃ W ∈ competitors V (box V (TwoShapes.high n)), ∀ q : Probe, eigen W q.order = q.level c U := by
  obtain ⟨_,_,_,_,_,_,W,hw,hh⟩ := structural c hv hj hp hu (Or.inr ⟨n,hn,rfl,he⟩) hm
  exact ⟨W,hw,fun q => congrFun hh q⟩

theorem full_strip (hu : Aperture.qualifies c V U) {x g : ℝ}
    (hx : Deck.Light U c.P g x) (he : U ∩ strip x (x+g) = ∅) :
    ∀ b ∈ Ioo x (x+g), c.slit U b ∈ competitors V univ ∧
      ∀ q : Probe, eigen (c.slit U b) q.order = q.level c U := by
  intro b hb
  have hb' : b ∈ Icc 0 c.P := ⟨hx.left.trans hb.1.le,hb.2.le.trans hx.right⟩
  have hz : ∀ y, (b,y) ∉ U := by
    intro y hy
    have h : (b,y) ∈ U ∩ strip x (x+g) := ⟨hy,hb⟩
    rwa [he,mem_empty_iff_false] at h
  obtain ⟨hy,hh⟩ := slit c hu hb' hz
  exact ⟨hy,fun q => congrFun hh q⟩

theorem optimal (hu : Aperture.qualifies c V U) (q : Probe)
    (hp : V*Quota.need (Aperture.best q.order) ≤ c.P^2)
    (he : V*q.level c U = Aperture.best q.order) :
    ∃ W ∈ competitors V (box V (Aperture.best q.order)), ∀ r : Probe, eigen W r.order = r.level c U := by
  have hv : 0 < V := hu.2 ▸ hu.1.base.pos
  have hq : 1 ≤ q.order := Nat.succ_pos _
  have hE : 18 ≤ Aperture.best q.order := by linarith only [Aperture.ground hq]
  have hm : Pareto.Minimal c V U {q} := by
    rintro ⟨X,hx,h⟩
    have ho : Aperture.qualifies (c.bundle q.α).base V X := ⟨c.periodic_bundle hx.1 q.α,hx.2⟩
    have hh : Aperture.best q.order ≤ V*q.level c X :=
      (Quota.pointwise (c.bundle q.α) q.hd q.hj rfl ho hp).1
    exact hh.not_gt ((mul_lt_mul_of_pos_left (h q rfl) hv).trans_eq he)
  exact closed c hv (singleton_nonempty q) hE hp hu (by simpa using he.le) hm

end FlatContainers.Plane.Roll.Front
#print axioms FlatContainers.Plane.Roll.Front.flat_equal
#print axioms FlatContainers.Plane.Roll.Front.equal
#print axioms FlatContainers.Plane.Roll.Front.structural
#print axioms FlatContainers.Plane.Roll.Front.closed
#print axioms FlatContainers.Plane.Roll.Front.unrestricted
#print axioms FlatContainers.Plane.Roll.Front.full_strip
#print axioms FlatContainers.Plane.Roll.Front.optimal
