import Gpt.FlatDomainSobCount
import Gpt.FlatDomainSobInitial
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
A finite family below a given energy, together with a finite-rank
coordinate map. Only the weak equation on that family is used.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n : ℕ} {a t : ℝ}

def Spans := ∀ U, Body U → ∀ j, 1 ≤ j → Nonempty (Initial U (prefixV (eigen U) j))

structure Block (U : Region) (n : ℕ) (t : ℝ) where
  R : Coeff n →ₗ[ℂ] Domain U
  norm : ∀ x, ‖R x‖ = ‖x‖
  upper : ∀ x, ‖G U (R x)‖^2 ≤ t * ‖R x‖^2
  invariant : ∀ x, ∃ y, ∀ u : Domain U, ⟪G U (R x),G U u⟫_ℂ = ⟪(R y).val,u.val⟫_ℂ

def Block.empty (U : Region) (t : ℝ) : Block U 0 t where
  R := 0
  norm := by
    intro x
    rw [Subsingleton.elim x (0 : Coeff 0)]
    simp
  upper := by simp
  invariant := by
    intro x
    exact ⟨x,by simp⟩

theorem FiniteBelow.block (d : FiniteBelow) (h : Spans) (hr : Regular U) (t : ℝ) :
    Nonempty (Block U (d.count U t) t) := by
  rcases Nat.eq_zero_or_pos (d.count U t) with hz|hz
  · rw [hz]; exact ⟨Block.empty U t⟩
  have hu := d.body hr hz
  obtain ⟨b⟩ := h U hu _ hz
  refine ⟨⟨b.B,b.ortho,?_,fun x => ⟨diag _ x,b.weak x⟩⟩⟩
  intro x
  have hn := (d.counts hu hz).mp le_rfl
  change ‖grad ℂ volume axes U (b.B x)‖^2 ≤ t * ‖(b.B x).val‖^2
  rw [b.energy,b.ortho]
  exact first_order ((nonneg hu _).trans hn) (fun i =>
    ⟨nonneg hu _,(ordered hu i.isLt).trans hn⟩) x

namespace Block
variable (b : Block U n t)

def wave : Coeff n →L[ℂ] H :=
  ((Domain U).subtype.comp b.R).toContinuousLinearMap

def probe : Domain U →ₗ[ℂ] Coeff n :=
  b.wave.adjoint.toLinearMap.comp (Domain U).subtype

lemma perp {u : Domain U} (h : b.probe u = 0) (x : Coeff n) :
    ⟪(b.R x).val,u.val⟫_ℂ = 0 := by
  change ⟪b.wave x,u.val⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪x,b.probe u⟫_ℂ = 0
  rw [h,inner_zero_right]

lemma perp_grad {u : Domain U} (h : b.probe u = 0) (x : Coeff n) :
    ⟪G U (b.R x),G U u⟫_ℂ = 0 := by
  obtain ⟨y,hy⟩ := b.invariant x
  exact (hy u).trans (b.perp h y)

end Block
end FlatContainers.Plane.Dirichlet
