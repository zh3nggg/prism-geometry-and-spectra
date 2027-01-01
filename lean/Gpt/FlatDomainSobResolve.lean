import Gpt.FlatDomainSobBarrier
import Gpt.FlatDomainSobCoercive

/-!
Arbitrary compact sublevels give finite inclusive counts. A unit vector
of least energy orthogonal to the preceding modes has the next min-max
level provided the preceding complement inequality holds.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n : ℕ} {a t : ℝ}

def Compactness := ∀ U, Body U → Rellich ℂ volume axes U

theorem finite_below (h : Compactness) : FiniteBelow := by
  intro U hu t
  obtain ⟨s,hs⟩ := finite_barrier (h U hu) (t+1)
  let n := Module.finrank ℂ (s → ℂ)
  refine ⟨n,lt_of_lt_of_le (show t < t+1 by linarith) ?_⟩
  apply le_csInf (show ((form U).admissible (n+1)).Nonempty from
    finite_trials volume axes hu.opens hu.inhabited _)
  rintro a ⟨_,R,hr,he⟩
  obtain ⟨x,hx,h1⟩ := Direct.kernel_unit R hr (Direct.readings ℂ s)
    (show n < Module.finrank ℂ (Coeff (n+1)) by simp [Coeff])
  exact (hs (R x) hx h1).trans ((he x).trans_eq (by rw [h1]; ring))

namespace Initial
variable (b : Initial U (prefixV (eigen U) n))

def lower (b : Initial U (prefixV (eigen U) n)) :=
  ∀ v ∈ b.B.rangeᗮ, eigen U n * ‖v‖^2 ≤ ‖G U v‖^2

lemma zero : ∃ b : Initial U (prefixV (eigen U) 0), b.lower := by
  let b : Initial U (prefixV (eigen U) 0) := ⟨0,fun x => by
    rw [Subsingleton.elim x (0 : Coeff 0)]; simp,by simp⟩
  have he : eigen U 0 ≤ 0 := (form U).minmax
    ⟨le_rfl,0,fun _ _ _ => Subsingleton.elim _ _,by simp⟩
  exact ⟨b,fun v _ => (mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _)).trans (sq_nonneg _)⟩

lemma codim : Module.finrank ℂ b.B.range < Module.finrank ℂ (Coeff (n+1)) := by
  refine lt_of_le_of_lt (LinearMap.finrank_range_le b.B) ?_
  simp [Coeff]

lemma hit (ha : a ∈ (form U).admissible (n+1)) :
    ∃ v ∈ b.B.rangeᗮ, ‖v‖ = 1 ∧ ‖G U v‖^2 ≤ a := by
  obtain ⟨_,R,hr,he⟩ := ha
  let : FiniteDimensional ℂ b.B.range := LinearMap.finiteDimensional_range b.B
  obtain ⟨x,hx,h1⟩ := Direct.orthogonal_unit (X := Domain U) R hr b.B.range b.codim
  have h1' : ‖R x‖ = 1 := h1
  exact ⟨R x,hx,h1,(he x).trans_eq (by rw [h1']; ring)⟩

def block (hu : Body U) (ha : eigen U n ≤ a) : Block U n a where
  R := b.B
  norm := b.ortho
  upper := by
    intro x
    change ‖grad ℂ volume axes U (b.B x)‖^2 ≤ a * ‖(b.B x).val‖^2
    rw [b.energy,b.ortho]
    exact first_order ((nonneg hu _).trans ha) (fun i =>
      ⟨nonneg hu _,(ordered hu i.isLt).trans ha⟩) x
  invariant := fun x => ⟨diag _ x,b.weak x⟩

lemma price (hu : Body U) (hb : b.lower) {u : Domain U} (hp : u ∈ b.B.rangeᗮ)
    (h1 : ‖u‖ = 1) (hm : ∀ v ∈ b.B.rangeᗮ, ‖G U u‖^2 * ‖v‖^2 ≤ ‖G U v‖^2) :
    ‖G U u‖^2 = eigen U (n+1) := by
  apply le_antisymm
  · apply le_csInf (show ((form U).admissible (n+1)).Nonempty from
      finite_trials volume axes hu.opens hu.inhabited _)
    intro a ha
    obtain ⟨v,hv,hv1,he⟩ := b.hit ha
    have hh := hm v hv
    rw [hv1,one_pow,mul_one] at hh
    exact hh.trans he
  · by_contra! hlt
    have ha := hb u hp
    rw [h1,one_pow,mul_one] at ha
    let B := b.block hu ha
    have hf : B.probe u = 0 := by
      apply ext_inner_left ℂ
      intro x
      rw [inner_zero_right]
      change ⟪x,B.wave.adjoint u.val⟫_ℂ = 0
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (b.B.range.mem_orthogonal u).mp hp _ (LinearMap.mem_range_self b.B x)
    have hne : u ≠ 0 := by intro h; simp [h] at h1
    have hh := B.coercive hlt hf hne
    rw [h1,one_pow,mul_one] at hh
    exact lt_irrefl _ hh

end Initial
end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.finite_below
#print axioms FlatContainers.Plane.Dirichlet.Initial.price
