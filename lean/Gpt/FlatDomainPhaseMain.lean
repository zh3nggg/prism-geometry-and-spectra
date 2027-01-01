import Gpt.FlatDomainPhaseLoss
import Gpt.FlatDomainPhaseLimit

/-!
Comparison for the rankwise infimum over all phases. The hypotheses
Euclidean and EuclideanDiscrete concern only open subsets of the plane.
All cylinder comparisons and all numerical estimates are internal.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region}

lemma period_long (ho : c.Opened U) (hp : 65*area (c.slit U 0) ≤ c.P^2) :
    4*√(volumeScale c U) < c.P := by
  have hv := scale_pos ho
  have ha : area (c.slit U 0) = volumeScale c U*π := (div_mul_cancel₀ _ Real.pi_pos.ne').symm
  have hh : 16*volumeScale c U < 65*area (c.slit U 0) := by
    rw [ha]
    nlinarith only [hv,mul_lt_mul_of_pos_left Real.pi_gt_three hv]
  apply lt_of_pow_lt_pow_left₀ 2 c.pos.le
  rw [mul_pow,Real.sq_sqrt hv.le]
  linarith only [hh,hp]

theorem on_sheet (g : Euclidean) (ho : c.Opened U)
    (hp : 4*√(volumeScale c U) < c.P) (q : ℕ) (hq : 0 < q) :
    Sheet (planar (Cells.cut_body c ho hq) (scale_pos ho)) q := by
  apply Euclidean.sheet (Cells.cut_body c ho hq) (scale_pos ho) hq _ g
  · exact fun E h => Scalar.scalar_lower ho hp hq h
  rw [Cells.cut_area c ho,volumeScale,mul_assoc,mul_div_cancel₀ _ Real.pi_pos.ne']

theorem bridge (g : Euclidean) (ho : c.Opened U) (hp : 65*area (c.slit U 0) ≤ c.P^2) :
    ∃ D, Bridge (envelope ho (scale_pos ho)) D (ratio c (volumeScale c U)) :=
  Cells.connect ho (scale_pos ho) (range_ratio ho hp).2
    (fun n => on_sheet g ho (period_long ho hp) (n+2) (Nat.succ_pos _))

theorem comparison (g : Euclidean) (gd : EuclideanDiscrete) (ho : c.Opened U)
    (hp : 65*area (c.slit U 0) ≤ c.P^2) :
    Comparison (envelope ho (scale_pos ho)) := by
  obtain ⟨_,h⟩ := bridge g ho hp
  exact h.conclusion (seed gd ho hp (lower_envelope ho (scale_pos ho)))

end FlatContainers.Phase
#print axioms FlatContainers.Phase.bridge
#print axioms FlatContainers.Phase.comparison
