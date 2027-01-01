import Gpt.FlatDomainPhaseSignals

/-!
Uniform cost of the two ends of the opened cover. No constant
depends on the number of cells or the chosen phase.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

lemma sq_add {X : Type*} [NormedAddCommGroup X] (x y : X) :
    ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) _).trans ?_
  nlinarith only [sq_nonneg (‖x‖-‖y‖)]

variable (c : Deck)

lemma J_cost (p : State) :
    ‖(J c p).2‖^2 ≤ 2*(M c)^2 * (‖p.2‖^2+2*‖p.1‖^2) := by
  have hh (i : Fin 2) :
      ‖(J c p).2 i‖^2 ≤ 2*(M c)^2 * (‖p.2 i‖^2+‖p.1‖^2) := by
    have h₀ : ‖(mask_le c).mul ℂ (p.2 i)‖ ≤ M c * ‖p.2 i‖ := (mask_le c).le _
    have h₁ : ‖(mask_D c i).mul ℂ p.1‖ ≤ M c * ‖p.1‖ := (mask_D c i).le _
    refine (sq_add ((mask_le c).mul ℂ (p.2 i)) ((mask_D c i).mul ℂ p.1)).trans ?_
    have h := add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h₀ 2) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (by norm_num : (0:ℝ) ≤ 2))
    exact h.trans_eq (by ring)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

lemma boundary_cost (p : State) :
    ‖(J c p).2‖^2 + ‖(p-J c p).2‖^2 ≤
      2*‖p.2‖^2 + 6*(M c)^2 * (‖p.2‖^2 + 2*‖p.1‖^2) := by
  have h := sq_add p.2 (-(J c p).2)
  rw [norm_neg,← sub_eq_add_neg] at h
  change ‖(J c p).2‖^2 + ‖p.2-(J c p).2‖^2 ≤ _
  linarith only [h,J_cost c p]

def cost (v E : ℝ) := 2*E + 6*(M c)^2*(E+2*v)

lemma cost_pos {v E : ℝ} (hv : 0 < v) (he : 0 ≤ E) : 0 ≤ cost c v E := by
  unfold cost
  positivity

lemma spread_profit (a : UnitPhase) (n : ℕ) {p : State} (h : transfer (clip 0 c.P) p = p)
    {v E : ℝ} (hv : 0 < v) (he : 0 ≤ E) (hu : ‖p.1‖ = 1) (hg : v*‖p.2‖^2 ≤ E) :
    (n+2:ℕ)*(E-v*‖p.2‖^2) - cost c v E ≤
      E*‖(spread c a n p).1‖^2 - v*‖(spread c a n p).2‖^2 := by
  have ha := mul_le_mul_of_nonneg_left (spread_mass c a n h) he
  have hb := mul_le_mul_of_nonneg_left (boundary_cost c p) hv.le
  rw [hu] at ha hb
  rw [spread_energy c a n h,cost]
  push_cast
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hg (sq_nonneg (M c))]

variable {c} {U : Region} {v E : ℝ}

lemma out_profit (ho : c.Opened U) (a : UnitPhase) (n : ℕ)
    (u : (c.phaseTwist a).space U) (hv : 0 < v) (he : 0 ≤ E)
    (hu : ‖u‖ = 1) (hg : v*‖(c.phaseTwist a).grad U u‖^2 ≤ E) :
    (n+2:ℕ)*(E-v*‖(c.phaseTwist a).grad U u‖^2) - cost c v E ≤
      E*‖out ho a n u‖^2 - v*‖G (cut c (n+2) U) (out ho a n u)‖^2 := by
  have hx := (c.phaseTwist a).grad_mem u
  have hh : G (cut c (n+2) U) (out ho a n u) =
      (spread c a n (u.val,(c.phaseTwist a).grad U u)).2 :=
    Sob.grad_eq (u:=out ho a n u) (spread_mem c a ho.per hx n)
  rw [hh]
  exact spread_profit c a n (transfer_clip.mpr ((c.phaseTwist a).inside hx)) hv he hu hg

end FlatContainers.Phase.Cells
