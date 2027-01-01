import Gpt.FlatDomainPhaseConclusion
import Gpt.FlatDomainPhaseMeter
import Gpt.FlatDomainTightQuota

/-!
The small ranks are read directly from the common replacement theorem.
Infima over all phases are used at individual indices, with no common
minimizer assumed. The only outside input here is Euclidean comparison.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll

/-- External planar discrete comparison in the normalization of this paper. -/
def EuclideanDiscrete := ∀ U : Region, ∀ h : Body U,
  Discrete (planar h (div_pos h.pos Real.pi_pos))

def Envelope (A : UnitPhase → Ladder) (L : Ladder) :=
  ∀ i, IsGLB (Set.range (fun a => (A a).z i)) (L.z i)

variable {c : Deck} {U : Region} {L : Ladder} {A : UnitPhase → Ladder}

lemma Envelope.le (h : Envelope A L) (a : UnitPhase) (i : ℕ) :
    L.z i ≤ (A a).z i := (h i).1 ⟨a,rfl⟩

lemma Envelope.lower (h : Envelope A L) (i : ℕ) {b : ℝ} (hb : ∀ a, b ≤ (A a).z i) :
    b ≤ L.z i := (h i).2 (by rintro _ ⟨a,rfl⟩; exact hb a)

lemma range_ratio (ho : c.Opened U) (hp : 65*area (c.slit U 0) ≤ c.P^2) :
    0 ≤ ratio c (volumeScale c U) ∧ ratio c (volumeScale c U) ≤ 1/20 := by
  refine ⟨(ratio_pos c (scale_pos ho)).le,?_⟩
  have he : ratio c (volumeScale c U) = area (c.slit U 0)*π/c.P^2 := by
    unfold ratio volumeScale Deck.freq
    have := c.pos
    have := Real.pi_pos
    field_simp
  rw [he,div_le_iff₀ (sq_pos_of_pos c.pos)]
  linarith only [hp,mul_lt_mul_of_pos_left Real.pi_lt_d2 ho.base.pos,ho.base.pos]

lemma seed_cost (ho : c.Opened U) (hp : 65*area (c.slit U 0) ≤ c.P^2) :
    area (c.slit U 0)*Quota.need 156 ≤ c.P^2 := by
  have ht := Quota.need_lt (E:=156) (by norm_num)
  have he : Quota.fee 156 ≤ 65 := by
    unfold Quota.fee
    have h : Slices.arcs 156 ≤ 13 := Nat.ceil_le.mpr (by norm_num)
    linarith only [show (Slices.arcs 156:ℝ) ≤ 13 by exact_mod_cast h]
  linarith only [hp,mul_le_mul_of_nonneg_left (ht.le.trans he) ho.base.pos.le]

theorem seed (g : EuclideanDiscrete) (ho : c.Opened U)
    (hp : 65*area (c.slit U 0) ≤ c.P^2)
    (h : Envelope (lane ho (scale_pos ho)) L) : Small L := by
  obtain ⟨Y,hy,ha,hY⟩ := Quota.phase_planar c ho (by norm_num : (18:ℝ) ≤ 156) (seed_cost ho hp)
  intro k hk _ hz
  let V := area (c.slit U 0)
  let v := volumeScale c U
  have hv : 0 < v := scale_pos ho
  have he (a : UnitPhase) (i : ℕ) :
      V*(c.phaseTwist a).eigen U (i+1) = π*(lane ho hv a).z i := by
    rw [lane_z]
    unfold v volumeScale V
    have := Real.pi_pos
    field_simp
  refine ⟨planar hy (div_pos hy.pos Real.pi_pos),?_,g Y hy⟩
  intro i hi
  rw [planar_z,ha]
  have hl := (L.ordered (show i ≤ k-1 by omega)).trans hz
  change v*Dirichlet.eigen Y (i+1) ≤ L.z i
  have hm : min (v*Dirichlet.eigen Y (i+1)) (156/π) ≤ L.z i := by
    apply h.lower
    intro a
    rcases le_total (156/π) ((lane ho hv a).z i) with hh|hh
    · exact (min_le_right _ _).trans hh
    have hg : V*(c.phaseTwist a).eigen U (i+1) ≤ 156 := by
      rw [he]
      exact (le_div_iff₀' Real.pi_pos).mp hh
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      (hY a (i+1) (Nat.succ_pos _) hg).1 hv.le)
  exact (min_le_iff.mp hm).resolve_right (by
    intro hh
    have ht := (div_le_iff₀ Real.pi_pos).mp (hh.trans hl)
    linarith only [ht,Real.pi_lt_d2])

end FlatContainers.Phase

