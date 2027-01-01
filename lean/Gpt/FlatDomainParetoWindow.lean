import Gpt.FlatDomainParetoWide

/-!
Preserve the quantitative improvement under the floor-quota packing.
The common competitor works at every rank and over every choice of
finite-dimensional unitary boundary condition.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Pareto
open Real MeasureTheory Set Filter Sections Slices Cylinder Deck Quota Dirichlet Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

universe u

variable {U : Region} {x E t g V F : ℝ} {n : ℕ} (c : Deck)

lemma factor (ho : c.Opened U) (hv : area (c.slit U 0) = V) (hx : Light U c.P g x) :
    0 < V-land U g x/10 := by
  linarith only [land_le c ho hx,hv,ho.base.pos]

theorem packed (ho : c.Opened U) (hv : area (c.slit U 0) = V)
    (hE : 18 ≤ E) (he : E < F) (hp : Budget V F c.P g) (hx : Light U c.P g x) :
    ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square (Real.sqrt (V*room E)) ∧
      ∀ (α : Phase) j, 1 ≤ j → V*(c.phaseTwist α).eigen U j ≤ E →
        V*Dirichlet.eigen Y j ≤ (V-land U g x/10)*(c.phaseTwist α).eigen U j := by
  have hv' : 0 < V := hv ▸ ho.base.pos
  obtain ⟨X,hX,ha,h⟩ := Pareto.phase c ho hv (hE.trans he.le) he hp hx
  let D := Dirichlet.finite_below Dirichlet.compactness
  let n := D.count X (E/area X)
  have hc (α : Phase) (j : ℕ) (hj : 1 ≤ j)
      (hj' : V*(c.phaseTwist α).eigen U j ≤ E) : j ≤ n := by
    refine (D.counts hX hj).mpr ?_
    rw [le_div_iff₀ hX.pos,mul_comm,ha]
    exact (h α j hj hj').trans ((mul_le_mul_of_nonneg_right
      (sub_le_self _ (div_nonneg (show 0 ≤ land U g x from measureReal_nonneg) (by norm_num)))
      (((c.phaseTwist α).compact (c.phase_open ho α)).nonneg _)).trans hj')
  rcases Nat.eq_zero_or_pos n with hz|hn
  · let t := Real.sqrt V
    have ht : 0 < t := Real.sqrt_pos.mpr hv'
    refine ⟨_,unit_square.toBody.scale ht,?_,?_,?_⟩
    · rw [area_scale ht,unit_square.unit,mul_one,Real.sq_sqrt hv'.le]
    · refine (scale_square (Subset.rfl : square 1 ⊆ square 1) ht).trans (Endpoint.expand ?_)
      rw [mul_one]
      apply Real.sqrt_le_sqrt
      exact le_mul_of_one_le_right hv'.le (Quota.spare hE)
    · intro α j hj he'
      exact ((hj.trans (hc α j hj he')).not_gt (by rw [hz]; exact Nat.zero_lt_one)).elim
  have he' : area X*Dirichlet.eigen X n ≤ E := by
    rw [mul_comm,← le_div_iff₀ hX.pos]
    exact (D.counts hX hn).mp le_rfl
  obtain ⟨Y,hy,hy',hs,hle⟩ := planar hX hn he'
  rw [ha] at hs
  refine ⟨Y,hy,hy'.trans ha,hs,?_⟩
  intro α j hj hj'
  exact (mul_le_mul_of_nonneg_left (hle j hj (hc α j hj hj')) hv'.le).trans (h α j hj hj')

theorem window (ho : c.Opened U) (hv : area (c.slit U 0) = V)
    (hE : 18 ≤ E) (he : E < F) (hp : Budget V F c.P g) :
    ∃ x Y, Light U c.P g x ∧ Body Y ∧ area Y = V ∧ Y ⊆ square (Real.sqrt (V*room E)) ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ j, 1 ≤ j → V*(model c R h).level U j ≤ E →
          V*Dirichlet.Vector.level r Y j ≤ (V-land U g x/10)*(model c R h).level U j := by
  obtain ⟨x,hx⟩ := light_exists ho.base (within c (hE.trans he.le) hp)
  obtain ⟨Y,hy,ha,hs,h⟩ := packed c ho hv hE he hp hx
  refine ⟨x,Y,hx,hy,ha,hs,?_⟩
  intro X _ _ _ R r h' hr j hj hj'
  have ht : (model c R h').base.Opened U := c.periodic_bundle ho (Classical.choice (frame R h')).α
  obtain ⟨i,hi⟩ := (model c R h').row ht hr hj
  rw [Dirichlet.Vector.repeated hy hr hj]
  have hv' : 0 < V := hv ▸ ho.base.pos
  have hl := h ((model c R h').α i) (index r j) (Nat.succ_pos _)
    ((mul_le_mul_of_nonneg_left hi hv'.le).trans hj')
  exact hl.trans (mul_le_mul_of_nonneg_left hi (factor c ho hv hx).le)

end FlatContainers.Plane.Roll.Pareto
#print axioms FlatContainers.Plane.Roll.Pareto.packed
#print axioms FlatContainers.Plane.Roll.Pareto.window
