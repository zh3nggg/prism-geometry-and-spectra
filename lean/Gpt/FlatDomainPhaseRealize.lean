import Gpt.FlatDomainPhasePair

/-!
Compactness in the phase parameter. An independent minimizing
unitary phase exists at every rank.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

namespace Gauge
variable {c : Deck} {U : Region} {v : ℝ}

def orbit (c : Deck) (t : ℝ) : UnitPhase := ⟨carrier t c.step,unit t c.step⟩

lemma orbit_step (c : Deck) (s t : ℝ) :
    carrier (t-s) c.step * (orbit c s).val = (orbit c t).val := by
  change carrier _ _ * carrier _ _ = carrier _ _
  rw [carrier_eq,carrier_eq,carrier_eq,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  rw [← add_mul,sub_add_cancel]

lemma onto (c : Deck) (a : UnitPhase) :
    ∃ t ∈ Icc (-c.freq) c.freq, orbit c t = a := by
  obtain ⟨r,s,hr,h,_⟩ := opposed c one a
  change carrier r c.step * 1 = a.val at h
  rw [mul_one] at h
  exact ⟨r,abs_le.mp (by linarith only [hr,abs_nonneg s]),Subtype.ext h⟩

lemma orbit_continuous (ho : c.Opened U) (hv : 0 < v) (i : ℕ) :
    Continuous (fun t => √((lane ho hv (orbit c t)).z i)) := by
  apply LipschitzWith.continuous (K:=⟨√v,Real.sqrt_nonneg _⟩)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  change - (√v*|s-t|) ≤ _ ∧ _ ≤ √v*|s-t|
  have h₀ := scaled ho hv (orbit_step c s t) i
  have h₁ := scaled ho hv (orbit_step c t s) i
  rw [abs_sub_comm t s] at h₀
  constructor <;> linarith only [h₀,h₁]

end Gauge

variable {c : Deck} {U : Region} {v : ℝ}

theorem realized (ho : c.Opened U) (hv : 0 < v) (i : ℕ) :
    ∃ a : UnitPhase, (lane ho hv a).z i = (envelope ho hv).z i := by
  obtain ⟨t,_,ht⟩ := (isCompact_Icc : IsCompact (Icc (-c.freq) c.freq)).exists_isMinOn
    (nonempty_Icc.mpr (neg_le_self c.pos_freq.le)) (Gauge.orbit_continuous ho hv i).continuousOn
  refine ⟨Gauge.orbit c t,le_antisymm ?_ ((lower_envelope ho hv).le _ _)⟩
  apply (lower_envelope ho hv).lower
  intro a
  obtain ⟨s,hs,rfl⟩ := Gauge.onto c a
  exact (Real.sqrt_le_sqrt_iff (lane ho hv (Gauge.orbit c s) |>.pos i)).mp (ht hs)

end FlatContainers.Phase
#print axioms FlatContainers.Phase.realized
