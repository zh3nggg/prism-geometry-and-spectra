import Gpt.FlatDomainPhaseCells
import Gpt.FlatDomainPhaseGrid

/-!
Read one cell of a wave. The Fourier transform takes place after reading,
so no change of coordinates or boundary conditions enters Parseval.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

lemma clip_clip (a b : ℝ) (u : H) : clip a b (clip a b u) = clip a b u := by
  apply clip_eq.mpr
  filter_upwards [clip_ae a b u] with z h hz
  exact h.trans (indicator_of_notMem hz _)

lemma clip_le (a b : ℝ) (u : H) : ‖clip a b u‖ ≤ ‖u‖ := by
  have hh := (selector a b).le u
  rw [one_mul] at hh
  exact hh

lemma clip_void {a b d e : ℝ} {u : H} (hu : clip a b u = u)
    (h : b ≤ d ∨ e ≤ a) : clip d e u = 0 := by
  apply Lp.ext
  filter_upwards [clip_ae d e u,clip_eq.mp hu,Lp.coeFn_zero ℂ 2 volume] with z hz hz' h0
  rw [h0,hz]
  by_cases hi : z ∈ Roll.band d e
  · rw [indicator_of_mem hi]
    apply hz'
    change ¬(a < z.1 ∧ z.1 ≤ b)
    change d < z.1 ∧ z.1 ≤ e at hi
    intro hi'
    rcases h with h | h <;> linarith
  exact indicator_of_notMem hi _

lemma clip_join (u : H) {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) :
    clip a d u = clip a b u + clip b d u := by
  apply Lp.ext
  filter_upwards [clip_ae a d u,Lp.coeFn_add (clip a b u) (clip b d u),
    clip_ae a b u,clip_ae b d u] with z hz h h₀ h₁
  rw [hz,h]
  change _ = clip a b u z + clip b d u z
  rw [h₀,h₁,band_add hab hbd,indicator_union_of_disjoint (band_disjoint _ _ _)]

variable (c : Deck)

def send (i : ℕ) := tau (i*c.P)
def read (i : ℕ) := (clip 0 c.P).comp (tau (-(i*c.P)))

lemma read_inside (i : ℕ) (u : H) : clip 0 c.P (read c i u) = read c i u :=
  clip_clip _ _ _

lemma read_cell (i : ℕ) (u : H) :
    read c i u = tau (-(i*c.P)) (clip (i*c.P) ((i+1:ℕ)*c.P) u) := by
  rw [moved_clip,← cell_shift,neg_add_cancel,neg_add_cancel_left]
  rfl

lemma read_norm (q : ℕ) (u : H) :
    ∑ i ∈ Finset.range q, ‖read c i u‖^2 = ‖clip 0 (q*c.P) u‖^2 := by
  induction q with
  | zero =>
    have hh := clip_void (clip_clip 0 0 u) (Or.inl (le_refl 0) : (0:ℝ) ≤ 0 ∨ (0:ℝ) ≤ 0)
    rw [clip_clip] at hh
    simp [hh]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,read_cell,tau_norm]
    exact (clip_split u (mul_nonneg (Nat.cast_nonneg n) c.pos.le)
      (by rw [← cell_shift]; linarith [c.pos])).symm

lemma send_inside {u : H} (hu : clip 0 c.P u = u) (i : ℕ) :
    clip (i*c.P) ((i+1:ℕ)*c.P) (send c i u) = send c i u := by
  have hh := moved_clip (i*c.P) 0 c.P u
  rw [hu,add_zero,cell_shift] at hh
  exact hh.symm

lemma read_send {u : H} (hu : clip 0 c.P u = u) (i j : ℕ) :
    read c i (send c j u) = if i = j then u else 0 := by
  by_cases h : i = j
  · rw [ite_eq_left h,h,read_cell,send_inside c hu,send,tau_add,neg_add_cancel,tau_zero]
  have hi : ((j+1:ℕ):ℝ)*c.P ≤ i*c.P ∨ ((i+1:ℕ):ℝ)*c.P ≤ j*c.P := by
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) c.pos.le)
    exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) c.pos.le)
  rw [ite_eq_right h,read_cell,clip_void (send_inside c hu j) hi,map_zero]

lemma read_inner (i : ℕ) (u v : H) :
    ⟪read c i u,v⟫_ℂ = ⟪u,send c i (clip 0 c.P v)⟫_ℂ :=
  ((selector 0 c.P).self (tau (-(i*c.P)) u) v).trans (tau_inner _ _ _)

lemma send_inner (i : ℕ) {u : H} (hu : clip 0 c.P u = u) (v : H) :
    ⟪send c i u,v⟫_ℂ = ⟪u,read c i v⟫_ℂ := by
  have hh := read_inner c i v u
  rw [hu] at hh
  simpa only [inner_conj_symm] using congrArg (conj : ℂ →+* ℂ) hh.symm

def fold (a : UnitPhase) (q : ℕ) : H →L[ℂ] H :=
  ∑ i ∈ Finset.range q, conj (a.val^i) • read c i

lemma fold_eq (a : UnitPhase) (q : ℕ) (u : H) :
    fold c a q u = ∑ i ∈ Finset.range q, conj (a.val^i) • read c i u := by
  simp [fold]

lemma fold_inside (a : UnitPhase) (q : ℕ) (u : H) :
    clip 0 c.P (fold c a q u) = fold c a q u := by
  simp only [fold_eq,map_sum,map_smul,read_inside]

lemma fold_parseval (a : UnitPhase) (q : ℕ) (u : H) :
    ∑ i : Fin q, ‖fold c (Grid.phase a i) q u‖^2 = q * ‖clip 0 (q*c.P) u‖^2 := by
  have hh := Grid.parseval a (fun i : Fin q => read c i.val u)
  have he (k : Fin q) : fold c (Grid.phase a k) q u =
      ∑ i : Fin q, conj ((Grid.phase a k).val^i.val) • read c i.val u :=
    (fold_eq c _ _ _).trans (Fin.sum_univ_eq_sum_range
      (fun i => conj ((Grid.phase a k).val^i) • read c i u) _).symm
  simp_rw [he]
  rw [hh,Fin.sum_univ_eq_sum_range (fun i => ‖read c i u‖^2),read_norm]

end FlatContainers.Phase.Cells
