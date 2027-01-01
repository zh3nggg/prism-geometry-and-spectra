import Gpt.FlatDomainPhaseSpread
import Gpt.FlatDomainPhaseReverse

/-!
The opening map has Bessel bound q on a full grid. The two boundary
multipliers are contractions and the same for all phases.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable (c : Deck)

def filterCell (n i : ℕ) : H →L[ℂ] H :=
  if i = 0 then (mask_le c).mul ℂ else if i = n+1 then
    ContinuousLinearMap.id ℂ H - (mask_le c).mul ℂ else ContinuousLinearMap.id ℂ H

lemma filter_fst (n i : ℕ) (p : State) :
    (piece c n p i).1 = filterCell c n i p.1 := by
  unfold piece filterCell
  split_ifs <;> rfl

lemma filter_self (n i : ℕ) (u v : H) :
    ⟪filterCell c n i u,v⟫_ℂ = ⟪u,filterCell c n i v⟫_ℂ := by
  unfold filterCell
  split_ifs
  · exact (mask_le c).self u v
  · change ⟪u-(mask_le c).mul ℂ u,v⟫_ℂ = ⟪u,v-(mask_le c).mul ℂ v⟫_ℂ
    rw [inner_sub_left,inner_sub_right,(mask_le c).self]
  rfl

lemma filter_le (n i : ℕ) (u : H) : ‖filterCell c n i u‖^2 ≤ ‖u‖^2 := by
  have hh : ∀ᵐ x ∂volume, ‖filterCell c n i u x‖^2 ≤ ‖u x‖^2 := by
    filter_upwards [(mask_le c).act u,Lp.coeFn_sub u ((mask_le c).mul ℂ u)] with x hx h
    obtain ⟨hl,hr⟩ := mask_bound c x
    unfold filterCell
    split_ifs
    · rw [hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg hl]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hr) _
    · change ‖(u-(mask_le c).mul ℂ u : H) x‖^2 ≤ _
      rw [h,Pi.sub_apply,hx,← one_smul ℝ (u x),smul_smul,mul_one,← sub_smul,one_smul,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) _
    exact le_rfl
  rw [wave_norm,wave_norm]
  exact integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)) hh

def signal (a : UnitPhase) (n : ℕ) (v : H) :=
  ∑ i : Fin (n+2), conj (a.val^i.val) • filterCell c n i.val (read c i.val v)

lemma spread_inner (a : UnitPhase) (n : ℕ) {p : State} (h : transfer (clip 0 c.P) p = p)
    (v : H) : ⟪(spread c a n p).1,v⟫_ℂ = ⟪p.1,signal c a n v⟫_ℂ := by
  rw [spread_fst,echo_inner c a _ _ (fun i => (transfer_clip.mp (piece_inside c h n i)).1),
    ← Fin.sum_univ_eq_sum_range,signal,inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right,filter_fst,filter_self]

lemma signal_le (a : UnitPhase) (n : ℕ) (v : H) :
    ∑ i : Fin (n+2), ‖signal c (Grid.phase a i) n v‖^2 ≤ ((n+2:ℕ):ℝ)*‖v‖^2 := by
  unfold signal
  rw [Grid.parseval a (fun i : Fin (n+2) => filterCell c n i.val (read c i.val v))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖filterCell c n i (read c i v)‖^2)]
  apply (Finset.sum_le_sum fun i _ => filter_le c n i (read c i v)).trans
  rw [read_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (clip_le _ _ _) _

variable {c} {U : Region}

def out (ho : c.Opened U) (a : UnitPhase) (n : ℕ) (u : (c.phaseTwist a).space U) :
    Domain (cut c (n+2) U) := ⟨(spread c a n (u.val,(c.phaseTwist a).grad U u)).1,
      dom_iff.mpr ⟨_,spread_mem c a ho.per ((c.phaseTwist a).grad_mem u) n⟩⟩

lemma out_inner (ho : c.Opened U) (a : UnitPhase) (n : ℕ) (u : (c.phaseTwist a).space U)
    (v : H) : ⟪(out ho a n u).val,v⟫_ℂ = ⟪u.val,signal c a n v⟫_ℂ :=
  spread_inner c a n (transfer_clip.mpr ((c.phaseTwist a).inside ((c.phaseTwist a).grad_mem u))) v

lemma out_cell (ho : c.Opened U) (a : UnitPhase) (n : ℕ) {k : ℕ}
    (b : ((c.phaseTwist a).form U).Flag k) (v : H) :
    ∑ i : Fin k, ‖⟪(out ho a n (mode b i)).val,v⟫_ℂ‖^2 ≤ ‖signal c a n v‖^2 := by
  refine le_trans ?_ ((mode_on b).sum_inner_products_le (s:=Finset.univ) (signal c a n v))
  exact Finset.sum_le_sum fun i _ => (congrArg (fun z : ℂ => ‖z‖^2)
    (out_inner ho a n (mode b i) v)).le

lemma out_bessel (ho : c.Opened U) (a : UnitPhase) (n : ℕ) (k : Fin (n+2) → ℕ)
    (b : ∀ i, ((c.phaseTwist (Grid.phase a i)).form U).Flag (k i)) :
    Bessel (fun z : Σ i, Fin (k i) =>
      (out ho (Grid.phase a z.1) n (mode (b z.1) z.2)).val) (n+2:ℕ) := by
  intro v
  rw [Fintype.sum_sigma]
  exact (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => out_cell ho (Grid.phase a i) n (b i) v)).trans (signal_le c a n v)

end FlatContainers.Phase.Cells
