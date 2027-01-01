import Mathlib.Tactic.IntervalCases
import Gpt.FlatDomainWideSecond
import Gpt.FlatDomainWideReserve

/-!
Only the first two ranks enter from the common planar replacement.
Both planar lower bounds are proved from the original first-level
inequality. No discrete planar moment comparison is used.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll Gauge
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {v E t s : ℝ} {a b : UnitPhase} {k n : ℕ}

structure Start (L : Ladder) : Prop where
  first : 5.75 ≤ L.z 0
  next : 11.5 ≤ L.z 1

structure Stock (L : Ladder) : Prop where
  mid : ∀ k : ℕ, k < 2000 → 2*k*(k+1:ℝ)+k*extra k ≤ L.pre k
  big : ∀ k : ℕ, 2000 ≤ k → claim L k 0.65

variable {L : Ladder} {D : ℝ → ℝ} {ρ : ℝ}

lemma short_cost (ho : c.Opened U) (hp : Long c U) :
    area (c.slit U 0)*Quota.need 72 ≤ c.P^2 := by
  have ht := Quota.need_lt (E:=72) (by norm_num)
  have he : Quota.fee 72 ≤ 30 := by
    unfold Quota.fee
    have h : Slices.arcs 72 ≤ 6 := Nat.ceil_le.mpr (by norm_num)
    linarith only [show (Slices.arcs 72:ℝ) ≤ 6 by exact_mod_cast h]
  unfold Long at hp
  refine le_trans ?_ hp
  rw [mul_comm (10*π)]
  exact mul_le_mul_of_nonneg_left (ht.le.trans (he.trans (by linarith only [Real.pi_gt_three])))
    ho.base.pos.le

lemma opening (ho : c.Opened U) (hp : Long c U) :
    Start (envelope ho (scale_pos ho)) := by
  obtain ⟨Y,hy,ha,hY⟩ := Quota.phase_planar c ho (by norm_num : (18:ℝ) ≤ 72) (short_cost ho hp)
  let V := area (c.slit U 0)
  let v := volumeScale c U
  have hv : 0 < v := scale_pos ho
  have he (a : UnitPhase) (i : ℕ) :
      V*(c.phaseTwist a).eigen U (i+1) = π*(lane ho hv a).z i := by
    rw [lane_z]
    unfold v volumeScale V
    have := Real.pi_pos
    field_simp
  have bound (z : ℝ) (i : ℕ) (hz : z*π ≤ 72)
      (hy' : z*π ≤ area Y * Dirichlet.eigen Y (i+1)) :
      z ≤ (envelope ho hv).z i := by
    apply (lower_envelope ho hv).lower
    intro a
    apply le_of_mul_le_mul_left _ Real.pi_pos
    rw [← he,mul_comm π z]
    by_cases h : V*(c.phaseTwist a).eigen U (i+1) ≤ 72
    · rw [ha] at hy'
      exact hy'.trans (mul_le_mul_of_nonneg_left (hY a (i+1) (Nat.succ_pos _) h).1 ho.base.pos.le)
    exact hz.trans (not_le.mp h).le
  constructor
  · exact bound 5.75 0 (by linarith only [Real.pi_lt_d2])
      ((show 5.75*π ≤ 18.15 by linarith only [Real.pi_lt_d2]).trans (Dirichlet.first Y hy))
  · exact bound 11.5 1 (by linarith only [Real.pi_lt_d2])
      ((show 11.5*π ≤ 36.3 by linarith only [Real.pi_lt_d2]).trans
        (PlaneCore.Positive.second hy))

theorem Control.stock (h : Control L D ρ) (hs : Start L) : Stock L := by
  refine ⟨?_,fun _ hk => h.reserve hk⟩
  intro k hk
  by_cases hh : 4 ≤ k
  · exact h.core_mid hh hk
  have ht := L.ordered (show 1 ≤ 2 by decide)
  have hb : k ≤ 3 := by omega
  interval_cases k <;> norm_num [Ladder.pre,Finset.sum_range_succ,extra] <;>
    linarith only [ht,hs.first,hs.next]

theorem Stock.all (h : Stock L) (k : ℕ) : 2*k*(k+1:ℝ) ≤ L.pre k := by
  rcases lt_or_ge k 2000 with hk|hk
  · exact (le_add_of_nonneg_right (by unfold extra; positivity)).trans (h.mid k hk)
  exact (le_add_of_nonneg_right (by positivity)).trans (h.big k hk)

theorem Stock.first (h : Stock L) : L.GlobalFirst := by
  intro E _
  rw [Ladder.mean,Ladder.bill]
  linarith only [h.all (L.n E),weyl_best E (L.n E)]

end FlatContainers.Phase.Wide

