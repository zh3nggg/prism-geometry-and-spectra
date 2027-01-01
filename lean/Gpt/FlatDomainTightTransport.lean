import Gpt.FlatDomainTightQuota

/-!
The energy constraint is imposed on the generators on both sides.
At a fixed rank the same upper set is obtained on the cylinder,
in the plane and in the square governed by the floor quota.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Quota

open Real MeasureTheory Set Filter Sections Slices Dirichlet Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {P E F V : ℝ} {n j d : ℕ} (T : Twist d)

theorem compare (ho : T.base.Opened U) (hd : 1 ≤ d) (_hj : 1 ≤ j) (hE : 18 ≤ E)
    (he : area (T.base.slit U 0)*T.level U j ≤ E)
    (hp : area (T.base.slit U 0)*need E ≤ T.P^2) :
    ∃ Y, Body Y ∧ area Y = area (T.base.slit U 0) ∧ Y ⊆ square (Real.sqrt (area (T.base.slit U 0)*room E)) ∧
      ∀ i, 1 ≤ i → i ≤ j → Dirichlet.Vector.level d Y i ≤ T.level U i ∧
        (T.base.Across U → Dirichlet.Vector.level d Y i < T.level U i) := by
  obtain ⟨Y,hy,ha,hs,h⟩ := bundle_window T.base ho hE hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro i hi hij
  have hh : T.level U i ≤ T.level U j := (T.compact ho hd).ordered hij
  exact h d hd T.α i hi ((mul_le_mul_of_nonneg_left hh ho.base.pos.le).trans he)

lemma fits (hv : 0 < V) (hp : V*need E ≤ T.P^2) :
    Real.sqrt (V*room E) ≤ T.P :=
  Real.sqrt_le_iff.mpr ⟨T.pos.le,(mul_le_mul_of_nonneg_left (need_floor E) hv.le).trans hp⟩

theorem upper_window (hv : 0 < V) (hd : 1 ≤ d) (hj : 1 ≤ j) (hE : 18 ≤ E) (hp : V*need E ≤ T.P^2) :
    T.upper V j (Iic E) = Dirichlet.Vector.upperSet d univ V j (Iic E) ∧
    T.upper V j (Iic E) = Dirichlet.Vector.upperSet d
      (square (Real.sqrt (V*room E))) V j (Iic E) := by
  rw [vector_upper V E hd hj,and_self]
  refine T.transport hd hj (fits T hv hp) (IsLowerSet.Iic E) ?_
  rintro U hu rfl he
  obtain ⟨Y,hy,ha,hs,hle⟩ := Quota.compare T hu hd hj hE he hp
  exact ⟨Y,hy,ha,hs,fun i hi hij => (hle i hi hij).1⟩

theorem upper_all (hv : 0 < V) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hp : V*need (TwoShapes.high (index d j)) ≤ T.P^2) :
    T.upper V j univ = Dirichlet.Vector.upperSet d univ V j univ ∧
    T.upper V j univ = Dirichlet.Vector.upperSet d
      (square (Real.sqrt (V*room (TwoShapes.high (index d j))))) V j univ := by
  rw [vector_all V hd hj,and_self]
  refine T.transport hd hj (fits T hv hp) isLowerSet_univ ?_
  rintro U hu rfl _
  have hn : 1 ≤ index d j := Nat.succ_pos _
  obtain ⟨Y,hy,ha,hs,hc⟩ := bundle_all T.base hu hn hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro i hi hij
  exact (hc d hd T.α i hi (hij.trans ((Dirichlet.Vector.index_iff hd hj).mp le_rfl))).1

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (c : Deck) (A : X ≃ₗᵢ[ℂ] X)

theorem operator_window (hv : 0 < V) (hd : Module.finrank ℂ X = d) (hd' : 1 ≤ d) (hj : 1 ≤ j)
    (hE : 18 ≤ E) (hp : V*need E ≤ c.P^2) :
    (model c A hd).upper V j (Iic E) = Dirichlet.Vector.upperSet d univ V j (Iic E) ∧
    (model c A hd).upper V j (Iic E) = Dirichlet.Vector.upperSet d
      (square (Real.sqrt (V*room E))) V j (Iic E) :=
  Quota.upper_window (model c A hd) hv hd' hj hE hp

theorem operator_all (hv : 0 < V) (hd : Module.finrank ℂ X = d) (hd' : 1 ≤ d) (hj : 1 ≤ j)
    (hp : V*need (TwoShapes.high (index d j)) ≤ c.P^2) :
    (model c A hd).upper V j univ = Dirichlet.Vector.upperSet d univ V j univ ∧
    (model c A hd).upper V j univ = Dirichlet.Vector.upperSet d
      (square (Real.sqrt (V*room (TwoShapes.high (index d j))))) V j univ :=
  Quota.upper_all (model c A hd) hv hd' hj hp

end FlatContainers.Plane.Roll.Quota
#print axioms FlatContainers.Plane.Roll.Quota.compare
#print axioms FlatContainers.Plane.Roll.Quota.operator_window
#print axioms FlatContainers.Plane.Roll.Quota.operator_all
