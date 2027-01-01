import Gpt.FlatDomainPhasePatch
import Gpt.FlatDomainPhaseSeam

/-!
Reassembling two-cell patches. There are exactly n unmodified cells
and two end cells. This is a finite sum in the Euclidean test closure.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable (c : Deck)

def piece (n : ℕ) (p : State) (i : ℕ) :=
  if i = 0 then J c p else if i = n+1 then p-J c p else p

lemma piece_split (n : ℕ) (p : State) (i : ℕ) :
    piece c n p i = (if i = n+1 then 0 else J c p) + (if i = 0 then 0 else p-J c p) := by
  by_cases h : i = 0
  · simp [piece,h]
  by_cases hh : i = n+1
  · simp [piece,hh]
  simp [piece,h,hh]

lemma piece_inside {p : State} (h : transfer (clip 0 c.P) p = p) (n i : ℕ) :
    transfer (clip 0 c.P) (piece c n p i) = piece c n p i := by
  unfold piece
  split_ifs <;> simp only [map_sub,J_inside c h,h]

def spread (a : UnitPhase) (n : ℕ) (p : State) : State :=
  ∑ i ∈ Finset.range (n+2), a.val^i • transfer (send c i) (piece c n p i)

lemma send_step (i : ℕ) (p : State) :
    transfer (send c i) (transfer (tau c.P) p) = transfer (send c (i+1)) p := by
  have hh (u : H) : send c i (tau c.P u) = send c (i+1) u := by
    rw [send,send,tau_add,cell_shift]
  exact Prod.ext (hh _) (PiLp.ext fun _ => hh _)

lemma spread_split (a : UnitPhase) (n : ℕ) (p : State) :
    spread c a n p =
      ∑ i ∈ Finset.range (n+1), a.val^i • transfer (send c i)
        (J c p + a.val • transfer (tau c.P) (p-J c p)) := by
  unfold spread
  simp only [piece_split,map_add,smul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ,ite_eq_left rfl,map_zero,smul_zero,add_zero]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_range.mp hi).ne]
  rw [Finset.sum_range_succ',ite_eq_left rfl,map_zero,smul_zero,add_zero]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ite_eq_right (Nat.succ_ne_zero _),map_smul,send_step,smul_smul,pow_succ]

variable {U : Region}

lemma push_patch (hp : c.Periodic U) {p : State} (ht : p ∈ Sob.graph ℂ volume axes (cut c 2 U))
    (n i : ℕ) (hi : i < n+1) :
    transfer (send c i) p ∈ Sob.graph ℂ volume axes (cut c (n+2) U) := by
  apply closure_minimal (s := (Sob.test ℂ volume axes (cut c 2 U) : Set State))
    (t := transfer (send c i) ⁻¹' (Sob.graph ℂ volume axes (cut c (n+2) U) : Set State)) ?_
    ((Sob.test ℂ volume axes (cut c (n+2) U)).isClosed_topologicalClosure.preimage
      (transfer (send c i)).continuous) ht
  intro x hx
  apply Sob.test_le
  apply translate_pair _ hx
  rintro z ⟨hz,hz'⟩
  refine ⟨(periodic c hp i z).mpr hz,?_⟩
  change 0 < z.1 ∧ z.1 < (2:ℕ)*c.P at hz'
  change 0 < z.1+i*c.P ∧ z.1+i*c.P < (n+2:ℕ)*c.P
  have hh := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ n by exact_mod_cast Nat.le_of_lt_succ hi)
    c.pos.le
  push_cast at hz' ⊢
  constructor
  · exact add_pos_of_pos_of_nonneg hz'.1 (mul_nonneg (Nat.cast_nonneg _) c.pos.le)
  linarith

theorem spread_mem (a : UnitPhase) (hp : c.Periodic U) {p : State}
    (ht : p ∈ (c.phaseTwist a).closed U) (n : ℕ) :
    spread c a n p ∈ Sob.graph ℂ volume axes (cut c (n+2) U) := by
  rw [spread_split]
  exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
    (push_patch c hp (patch c a hp ht) n i (Finset.mem_range.mp hi)))

def partialMap (j : Fin 2) : State →ₗ[ℂ] H where
  toFun p := p.2 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma spread_fst (a : UnitPhase) (n : ℕ) (p : State) :
    (spread c a n p).1 = echo c a (n+2) (fun i => (piece c n p i).1) := by
  change LinearMap.fst ℂ H K (spread c a n p) = _
  rw [spread,echo,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

lemma spread_snd (a : UnitPhase) (n : ℕ) (p : State) (j : Fin 2) :
    (spread c a n p).2 j = echo c a (n+2) (fun i => (piece c n p i).2 j) := by
  change partialMap j (spread c a n p) = _
  rw [spread,echo,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

lemma piece_sum (n : ℕ) (p : State) (f : State → ℝ) :
    ∑ i ∈ Finset.range (n+2), f (piece c n p i) =
      n*f p + f (J c p) + f (p-J c p) := by
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  have hh : ∑ i ∈ Finset.range n, f (piece c n p (i+1)) = n*f p := by
    calc
      _ = ∑ _ ∈ Finset.range n, f p := by
        exact Finset.sum_congr rfl fun i hi => by
          simp [piece,(Finset.mem_range.mp hi).ne]
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [hh]
  simp only [piece,Nat.succ_ne_zero,ite_false,ite_true]

lemma spread_mass (a : UnitPhase) (n : ℕ) {p : State} (h : transfer (clip 0 c.P) p = p) :
    n*‖p.1‖^2 ≤ ‖(spread c a n p).1‖^2 := by
  rw [spread_fst,echo_norm c a _ _ (fun i => (transfer_clip.mp (piece_inside c h n i)).1),
    piece_sum c n p (fun x => ‖x.1‖^2)]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

lemma spread_energy (a : UnitPhase) (n : ℕ) {p : State} (h : transfer (clip 0 c.P) p = p) :
    ‖(spread c a n p).2‖^2 = n*‖p.2‖^2 + ‖(J c p).2‖^2 + ‖(p-J c p).2‖^2 := by
  rw [← piece_sum c n p (fun x => ‖x.2‖^2)]
  simp only [PiLp.norm_sq_eq_of_L2,spread_snd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    echo_norm c a _ _ (fun i => (transfer_clip.mp (piece_inside c h n i)).2 j)

end FlatContainers.Phase.Cells
