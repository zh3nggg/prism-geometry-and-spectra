import Gpt.FlatDomainPhaseSeam
import Gpt.FlatDomainPhaseTrace

/-!
Fold a Euclidean flag without losing a single rank. The Bessel bound
is exact and Parseval applies to the two derivatives separately.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {c : Deck} {U : Region} {q : ℕ} {v : ℝ}

def phaseSum (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (q : ℕ) (E : ℝ) :=
  ∑ i : Fin q, (lane ho hv (Grid.phase a i)).mean E

def intoLane (ho : c.Opened U) (a : UnitPhase) (hq : 0 < q)
    (u : Domain (cut c q U)) : (c.phaseTwist a).space U :=
  ⟨fold c a q u.val,dom_iff.mpr ⟨_,folded c a ho.per hq (Sob.grad_mem u)⟩⟩

lemma intoLane_grad (ho : c.Opened U) (a : UnitPhase) (hq : 0 < q)
    (u : Domain (cut c q U)) (j : Fin 2) :
    (c.phaseTwist a).grad U (intoLane ho a hq u) j = fold c a q (G (cut c q U) u j) := by
  rw [(c.phaseTwist a).grad_eq (v:=intoLane ho a hq u)
    (folded c a ho.per hq (Sob.grad_mem u))]

lemma intoLane_mass (ho : c.Opened U) (a : UnitPhase) (hq : 0 < q)
    (u : Domain (cut c q U)) :
    ∑ i : Fin q, ‖intoLane ho (Grid.phase a i) hq u‖^2 = q * ‖u‖^2 := by
  have hh : clip 0 (q*c.P) u.val = u.val :=
    (transfer_clip.mp (cut_inside c ho.per hq (Sob.grad_mem u))).1
  change (∑ i : Fin q, ‖fold c (Grid.phase a i) q u.val‖^2) = _
  rw [fold_parseval,hh]
  rfl

lemma intoLane_energy (ho : c.Opened U) (a : UnitPhase) (hq : 0 < q)
    (u : Domain (cut c q U)) :
    (∑ i : Fin q, ‖(c.phaseTwist (Grid.phase a i)).grad U
      (intoLane ho (Grid.phase a i) hq u)‖^2) = q * ‖G (cut c q U) u‖^2 := by
  have hh : ∀ j, clip 0 (q*c.P) (G (cut c q U) u j) = G (cut c q U) u j :=
    (transfer_clip.mp (cut_inside c ho.per hq (Sob.grad_mem u))).2
  simp only [PiLp.norm_sq_eq_of_L2,intoLane_grad]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [fold_parseval,hh]

lemma intoLane_bessel (ho : c.Opened U) (a : UnitPhase) (hq : 0 < q) {k : ℕ}
    (b : (Dirichlet.form (cut c q U)).Flag k) :
    Bessel (fun i => (intoLane ho a hq (mode b i)).val) q := by
  intro w
  change (∑ i, ‖⟪fold c a q (mode b i).val,w⟫_ℂ‖^2) ≤ _
  simp_rw [fold_inner]
  apply ((mode_on b).sum_inner_products_le _).trans
  rw [echo_norm c a q _ (fun _ => clip_clip _ _ _),Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (clip_le _ _ _) _) (by positivity)

lemma folded_trace (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (hq : 0 < q)
    (E : ℝ) (b : (Dirichlet.form (cut c q U)).Flag ((planar (cut_body c ho hq) hv).n E)) :
    q * (planar (cut_body c ho hq) hv).mean E ≤ q * phaseSum ho hv a q E := by
  let k := (planar (cut_body c ho hq) hv).n E
  let A := fun i : Fin q => Grid.phase a i
  let y := fun (i : Fin q) (j : Fin k) => intoLane ho (A i) hq (mode b j)
  let r := fun (i : Fin q) (j : Fin k) =>
      E*‖y i j‖^2 - v*‖(c.phaseTwist (A i)).grad U (y i j)‖^2
  have hh (i : Fin q) : ∑ j : Fin k, r i j ≤ q*(lane ho hv (A i)).mean E :=
    trace_bound ((c.phaseTwist (A i)).compact (c.phase_open ho _)) hv E (y i)
      (intoLane_bessel ho _ hq b)
  rw [phaseSum,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i))
  rw [Ladder.mean,Ladder.bill_sum,← Fin.sum_univ_eq_sum_range,Finset.mul_sum,Finset.sum_comm]
  apply le_of_eq
  exact Finset.sum_congr rfl fun j _ => by
    unfold r y A
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
      intoLane_mass ho a hq (mode b j),intoLane_energy ho a hq (mode b j)]
    change q * (E - v * (Dirichlet.form (cut c q U)).level (j.val+1)) =
      E * (q * ‖mode b j‖^2) - v * (q * ‖(Dirichlet.form (cut c q U)).gradient (mode b j)‖^2)
    rw [mode_norm,mode_price]
    ring

theorem reverse (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (hq : 0 < q) (E : ℝ) :
    (planar (cut_body c ho hq) hv).mean E ≤ phaseSum ho hv a q E := by
  obtain ⟨b,_⟩ := (euclidean (cut_body c ho hq)).resolved ((planar (cut_body c ho hq) hv).n E)
  exact le_of_mul_le_mul_left (folded_trace ho hv a hq E b) (Nat.cast_pos.mpr hq)

end FlatContainers.Phase.Cells
#print axioms FlatContainers.Phase.Cells.reverse
