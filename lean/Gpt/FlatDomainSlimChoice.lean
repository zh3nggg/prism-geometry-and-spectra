import Gpt.FlatDomainSlimMinimal

/-!
One physical competitor for all positive ranks and all indices
in the closed window. In the non-improvable case all levels agree.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Sections Slices Dirichlet Dirichlet.Endpoint Envelope
open scoped ENNReal Pointwise

variable {U : Region} {P E L R : ℝ} {n : ℕ}

theorem alternative (hu : Body U) (hn : 1 ≤ n) (he : area U*eigen U n ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (area U*budget E)) ∧
      ((∀ i, 1 ≤ i → eigen Y i = eigen U i) ∨
       (∀ i, 1 ≤ i → i ≤ n → eigen Y i < eigen U i)) := by
  by_cases hm : Minimal U n
  · obtain ⟨Y,hy,ha,hs,hc⟩ := Slim.repack hu hn hm he
    have hh := Footprint.allowance_lt (Footprint.ceiling (energy hu hn he))
    exact ⟨Y,hy,ha,hs.trans (expand (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hh.le hu.pos.le))),Or.inl hc⟩
  unfold Endpoint.Minimal at hm
  push Not at hm
  obtain ⟨X,hx,ha,hc⟩ := hm
  have hw : area X*eigen X n ≤ E := by
    rw [ha]
    exact (mul_le_mul_of_nonneg_left (hc n hn le_rfl).le hu.pos.le).trans he
  obtain ⟨Y,hy,hY,hs,hc'⟩ := window hx hn hw
  rw [ha] at hs
  exact ⟨Y,hy,hY.trans ha,hs,Or.inr fun i hi hin => (hc' i hi hin).trans_lt (hc i hi hin)⟩

theorem simultaneous (hu : Body U) (he : area U*eigen U 1 ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (area U*budget E)) ∧
      ((∀ d, 1 ≤ d → ∀ i, 1 ≤ i → Vector.level d Y i = Vector.level d U i) ∨
       (∀ d, 1 ≤ d → ∀ i, 1 ≤ i → area U*Vector.level d U i ≤ E →
         Vector.level d Y i < Vector.level d U i)) := by
  let N := S.count U (E/area U)
  have hn : 1 ≤ N := (S.counts hu le_rfl).mpr ((le_div_iff₀' hu.pos).mpr he)
  have hw : area U*eigen U N ≤ E :=
    (le_div_iff₀' hu.pos).mp ((S.counts hu hn).mp (le_refl N))
  obtain ⟨Y,hy,ha,hs,hc⟩ := Slim.alternative hu hn hw
  refine ⟨Y,hy,ha,hs,?_⟩
  rcases hc with h|h
  · left
    intro d hd i hi
    rw [Vector.repeated hy hd hi,Vector.repeated hu hd hi,h (index d i) (Nat.succ_pos _)]
  · right
    intro d hd i hi hc
    rw [Vector.repeated hu hd hi] at hc
    rw [Vector.repeated hy hd hi,Vector.repeated hu hd hi]
    have hi' : 1 ≤ index d i := Nat.succ_pos _
    exact h _ hi' ((S.counts hu hi').mpr ((le_div_iff₀' hu.pos).mpr hc))

theorem alternative_all (hu : Body U) (hn : 1 ≤ n) :
    ∃ Y, Body Y ∧ area Y = area U ∧
      Y ⊆ square (Real.sqrt (area U*budget (TwoShapes.high n))) ∧
      ((∀ i, 1 ≤ i → eigen Y i = eigen U i) ∨
       (∀ i, 1 ≤ i → i ≤ n → eigen Y i < eigen U i)) := by
  rcases le_or_gt (area U*eigen U n) (TwoShapes.high n) with he|he
  · exact Slim.alternative hu hn he
  obtain ⟨X,hx,ha,hb,hc⟩ := TwoShapes.cheaper hu hn he
  obtain ⟨Y,hy,hy',hs,hle⟩ := window hx hn hb.le
  rw [ha] at hs
  exact ⟨Y,hy,hy'.trans ha,hs,Or.inr fun i hi hin => (hle i hi hin).trans_lt (hc i hi hin)⟩

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.alternative
#print axioms FlatContainers.Plane.Slim.simultaneous
#print axioms FlatContainers.Plane.Slim.alternative_all
