import Gpt.FlatDomainPhaseBook
import Gpt.FlatDomainCylRows
import Gpt.FlatDomainSobPhysical

/-!
Numerical ladders of the physical forms. Compactness gives divergence,
also for the twisted and vector forms. The scale v equals area divided
by pi for one period and stays fixed on a cover.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {T : Form X Y} {v : ℝ}

theorem diverges (h : T.CompactGraph) (E : ℝ) : ∃ i : ℕ, E < T.level (i+1) := by
  by_contra! hh
  let P (u : T.domain) := ‖u‖ = 1 ∧ ‖T.gradient u‖^2 ≤ E+1
  have hg (s : Finset T.domain) : ∃ u, P u ∧ ∀ v ∈ s, ⟪v,u⟫_ℂ = 0 := by
    let j := Module.finrank ℂ (s → ℂ)
    obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt (h.trials (j+1))
      ((hh j).trans_lt (lt_add_one _))
    obtain ⟨_,R,hr,he⟩ := ha
    obtain ⟨x,hx,h₁⟩ := Direct.kernel_unit R hr (Direct.readings ℂ s)
      (by simp [Coeff,j])
    have ht := he x
    rw [h₁,one_pow,mul_one] at ht
    exact ⟨_,⟨h₁,ht.trans ha'.le⟩,fun v hv => congrFun hx ⟨v,hv⟩⟩
  obtain ⟨u,hu,hp⟩ := exists_seq_of_forall_finset_exists P (fun x y => ⟪x,y⟫_ℂ = 0)
    (fun s _ => hg s)
  obtain ⟨φ,hφ,hc⟩ := h.rellich u (E+1) (fun m => (hu m).1.le) (fun m => (hu m).2)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc 1 zero_lt_one
  exact (Direct.separated (hu _).1 (hu _).1 (hp _ _ (hφ (Nat.lt_succ_self N)))).not_gt
    (hN N le_rfl (N+1) (Nat.le_succ N))

def meter (h : T.CompactGraph) (hv : 0 < v) : Ladder where
  z i := v*T.level (i+1)
  pos i := mul_nonneg hv.le (h.nonneg _)
  ordered _ _ hi := mul_le_mul_of_nonneg_left (h.ordered (Nat.succ_le_succ hi)) hv.le
  escapes E := by
    obtain ⟨i,hi⟩ := diverges h (E/v)
    exact ⟨i,(div_lt_iff₀' hv).mp hi⟩

lemma meter_z (h : T.CompactGraph) (hv : 0 < v) (i : ℕ) :
    (meter h hv).z i = v*T.level (i+1) := rfl

variable {U : Region} {c : Deck}

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

lemma euclidean (hu : Body U) : (Dirichlet.form U).CompactGraph := by
  have he : (Dirichlet.form U).link.range = graph ℂ volume axes U := by
    ext p
    constructor
    · rintro ⟨v,rfl⟩
      exact Sob.grad_mem v
    · intro hp
      let v : Domain U := ⟨p.1,dom_iff.mpr ⟨p.2,hp⟩⟩
      exact ⟨v,Prod.ext rfl (Sob.grad_eq (u:=v) hp)⟩
  exact ⟨finite_trials volume axes hu.opens hu.inhabited,by rw [he]; exact (Sob.test ℂ volume axes U).isClosed_topologicalClosure,
    Dirichlet.compactness U hu⟩

def planar (hu : Body U) (hv : 0 < v) := meter (euclidean hu) hv

lemma planar_z (hu : Body U) (hv : 0 < v) (i : ℕ) :
    (planar hu hv).z i = v*Dirichlet.eigen U (i+1) := rfl

abbrev UnitPhase := FlatContainers.Plane.Roll.Phase

def lane (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) :=
  meter ((c.phaseTwist a).compact (c.phase_open ho a)) hv

lemma lane_z (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (i : ℕ) :
    (lane ho hv a).z i = v*(c.phaseTwist a).eigen U (i+1) := rfl

def volumeScale (c : Deck) (U : Region) : ℝ := area (c.slit U 0)/π

lemma scale_pos (ho : c.Opened U) : 0 < volumeScale c U := div_pos ho.base.pos Real.pi_pos

def ratio (c : Deck) (v : ℝ) := v*c.freq^2

lemma ratio_pos (c : Deck) (hv : 0 < v) : 0 < ratio c v :=
  mul_pos hv (sq_pos_of_pos c.pos_freq)

end FlatContainers.Phase

