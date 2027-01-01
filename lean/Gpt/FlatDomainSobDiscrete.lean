import Gpt.FlatDomainSobMinimum
import Gpt.FlatDomainSobResolve
import Gpt.FlatDomainSobExtend

/-!
Induction through multiplicities, with an explicit variational price
and a complement inequality at each stage. The previous eigenspace
need not contain all modes of its last eigenvalue.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n : ℕ} {a t : ℝ}

namespace Initial
variable (b : Initial U (prefixV (eigen U) n))

lemma invariant : ∀ w ∈ b.B.range, ∃ z ∈ b.B.range, ∀ v, ⟪G U w,G U v⟫_ℂ = ⟪z,v⟫_ℂ := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,LinearMap.mem_range_self b.B (diag (prefixV (eigen U) n) x),b.weak x⟩

lemma advance (hr : Rellich ℂ volume axes U) (hu : Body U) (hb : b.lower) :
    ∃ c : Initial U (prefixV (eigen U) (n+1)), c.lower := by
  obtain ⟨a,ha⟩ := finite_trials volume axes hu.opens hu.inhabited (n+1)
  obtain ⟨w,hw,hw1,_⟩ := b.hit ha
  have hn : ∃ v ∈ b.B.rangeᗮ, v ≠ 0 := ⟨w,hw,by intro h; simp [h] at hw1⟩
  let : FiniteDimensional ℂ b.B.range := LinearMap.finiteDimensional_range b.B
  obtain ⟨u,hp,h1,hm,hv⟩ := next_mode hr b.B.range hn b.invariant
  have he := b.price hu hb hp h1 hm
  have hw' : ∀ v, ⟪G U u,G U v⟫_ℂ = (eigen U (n+1) : ℂ) * ⟪u.val,v.val⟫_ℂ := by
    rw [← he]
    exact hv
  refine ⟨b.extend u hp h1 hw',?_⟩
  intro v hv'
  rw [← he]
  exact hm v (Submodule.orthogonal_le (b.nested u) hv')

theorem resolved (hr : Rellich ℂ volume axes U) (hu : Body U) (n : ℕ) :
    ∃ b : Initial U (prefixV (eigen U) n), b.lower := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    exact b.advance hr hu hb

end Initial

theorem spans (h : Compactness) : Spans := by
  intro U hu j _
  exact ⟨(Initial.resolved (h U hu) hu j).choose⟩

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.Initial.resolved
#print axioms FlatContainers.Plane.Dirichlet.spans
