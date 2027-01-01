import Gpt.FlatDomainPhaseBudget

/-!
The opening loss is bounded independently of the size and origin
of the Fourier grid.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {v E : ℝ}

def allowance (ho : c.Opened U) (hv : 0 < v) (E : ℝ) :=
  (envelope ho hv).n E * cost c v E

lemma count_lane (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (E : ℝ) :
    (lane ho hv a).n E ≤ (envelope ho hv).n E :=
  (lane ho hv a).n_le.mpr (((envelope ho hv).edge E).trans_le ((lower_envelope ho hv).le a _))

lemma mode_advance (ho : c.Opened U) (hv : 0 < v) (he : 0 ≤ E) (a : UnitPhase) (n : ℕ)
    (b : ((c.phaseTwist a).form U).Flag ((lane ho hv a).n E))
    (i : Fin ((lane ho hv a).n E)) :
    (n+2:ℕ)*(lane ho hv a).gap E i.val - cost c v E ≤
    E*‖out ho a n (mode b i)‖^2 -
      v*‖(Dirichlet.form (cut c (n+2) U)).gradient (out ho a n (mode b i))‖^2 := by
  have hh : v*‖(c.phaseTwist a).grad U (mode b i)‖^2 = (lane ho hv a).z i.val :=
    congrArg (v * ·) (mode_price b i)
  have hg := hh.le.trans ((lane ho hv a).lt_n.mp i.isLt)
  apply le_trans _ (out_profit ho a n (mode b i) hv he (mode_norm b i) hg)
  exact (congrArg (fun x : ℝ => (n+2:ℕ)*(E-x) - cost c v E) hh.symm).le

lemma advance_lane (ho : c.Opened U) (hv : 0 < v) (he : 0 ≤ E) (a : UnitPhase) (n : ℕ)
    (b : ((c.phaseTwist a).form U).Flag ((lane ho hv a).n E)) :
    (n+2:ℕ)*(lane ho hv a).mean E - allowance ho hv E ≤
    ∑ i : Fin ((lane ho hv a).n E),
      (E*‖out ho a n (mode b i)‖^2 -
        v*‖(Dirichlet.form (cut c (n+2) U)).gradient (out ho a n (mode b i))‖^2) := by
  apply le_trans _ (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mode_advance ho hv he a n b i))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Ladder.mean,Ladder.bill_sum,← Fin.sum_univ_eq_sum_range]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (count_lane ho hv a E)) (cost_pos c hv he)) _

lemma many (ho : c.Opened U) (a : UnitPhase) (n : ℕ) (k : Fin (n+2) → ℕ)
    (b : ∀ i, ((c.phaseTwist (Grid.phase a i)).form U).Flag (k i))
    (hv : 0 < v) (E : ℝ) :
    (∑ i : Fin (n+2), ∑ j : Fin (k i),
      (E*‖out ho (Grid.phase a i) n (mode (b i) j)‖^2 -
        v*‖(Dirichlet.form (cut c (n+2) U)).gradient (out ho (Grid.phase a i) n (mode (b i) j))‖^2))
    ≤ (n+2:ℕ)*(planar (cut_body c ho (q:=n+2) (Nat.succ_pos _)) hv).mean E := by
  have hh := trace_bound (euclidean (cut_body c ho (q:=n+2) (Nat.succ_pos _))) hv E
    (fun z : Σ i, Fin (k i) => out ho (Grid.phase a z.1) n (mode (b z.1) z.2))
    (out_bessel ho a n k b)
  rw [Fintype.sum_sigma] at hh
  exact hh

theorem forward (ho : c.Opened U) (hv : 0 < v) (he : 0 ≤ E) (a : UnitPhase) (n : ℕ) :
    phaseSum ho hv a (n+2) E - allowance ho hv E ≤
      (planar (cut_body c ho (q:=n+2) (Nat.succ_pos _)) hv).mean E := by
  let k := fun i : Fin (n+2) => (lane ho hv (Grid.phase a i)).n E
  choose b hb using fun i : Fin (n+2) =>
    ((c.phaseTwist (Grid.phase a i)).compact (c.phase_open ho _)).resolved (k i)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.succ_pos (n+1)) : (0:ℝ) < (n+2:ℕ))
  refine le_trans ?_ (many ho a n k b hv E)
  refine le_trans ?_ (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => advance_lane ho hv he (Grid.phase a i) n (b i)))
  rw [phaseSum,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_sub]

end FlatContainers.Phase.Cells
#print axioms FlatContainers.Phase.Cells.forward
