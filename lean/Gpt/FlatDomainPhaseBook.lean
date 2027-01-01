import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
A spectrum in nondecreasing order with multiplicities. Array index zero is the first
eigenvalue. Every spectral sum uses the closed count. This convention also gives the
closed count at exponent zero because Lean uses zero to the power zero equal to one.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset
open Set (Icc)

structure Ladder where
  z : ℕ → ℝ
  pos : ∀ i, 0 ≤ z i
  ordered : Monotone z
  escapes : ∀ E, ∃ i, E < z i

abbrev FormSum := (ℝ → ℝ) →ₗ[ℝ] ℝ

namespace Ladder
variable (L : Ladder) {i k : ℕ} {E F c s : ℝ}

def n (E : ℝ) := Nat.find (L.escapes E)

lemma edge (E : ℝ) : E < L.z (L.n E) := Nat.find_spec (L.escapes E)

lemma lt_n : i < L.n E ↔ L.z i ≤ E := by
  constructor
  · intro hi
    exact le_of_not_gt (fun h => hi.not_ge (Nat.find_min' (L.escapes E) h))
  · intro hi
    exact lt_of_not_ge (fun h => (L.edge E).not_ge ((L.ordered h).trans hi))

lemma n_le : L.n E ≤ i ↔ E < L.z i := by
  rw [← not_lt,L.lt_n,not_le]

lemma n_mono (he : E ≤ F) : L.n E ≤ L.n F :=
  L.n_le.mpr (he.trans_lt (L.edge F))

def pre (k : ℕ) := ∑ i ∈ range k, L.z i

def bill (E : ℝ) (k : ℕ) := k*E - L.pre k

def mean (E : ℝ) := L.bill E (L.n E)

def loss (E : ℝ) := E^2/8 - L.mean E

def gap (E : ℝ) (i : ℕ) := E - L.z i

def eval (E : ℝ) : FormSum where
  toFun f := ∑ i ∈ range (L.n E), f (L.gap E i)
  map_add' f g := by simp [sum_add_distrib]
  map_smul' t f := by simp [mul_sum]

def moment (s E : ℝ) := L.eval E (fun x => x ^ s)

lemma act (E : ℝ) (f : ℝ → ℝ) :
    L.eval E f = ∑ i ∈ range (L.n E), f (L.gap E i) := rfl

lemma moment_zero (E : ℝ) : L.moment 0 E = L.n E := by
  simp [moment,act]

lemma pre_zero : L.pre 0 = 0 := by simp [pre]

lemma pre_step (k : ℕ) : L.pre (k+1) = L.pre k + L.z k := sum_range_succ _ _

lemma pre_pos (k : ℕ) : 0 ≤ L.pre k := sum_nonneg (fun i _ => L.pos i)

lemma pre_le {k : ℕ} (hk : k ≤ L.n E) : L.pre k ≤ k*E := by
  have hh : ∀ i ∈ range k, L.z i ≤ E :=
    fun i hi => L.lt_n.mp ((mem_range.mp hi).trans_le hk)
  simpa only [pre,sum_const,card_range,nsmul_eq_mul] using sum_le_sum hh

lemma mean_pos (E : ℝ) : 0 ≤ L.mean E := sub_nonneg.mpr (L.pre_le le_rfl)

lemma mean_zero : L.mean 0 = 0 :=
  le_antisymm (by simp [mean,bill,L.pre_pos]) (L.mean_pos _)

lemma gap_mem (hi : i < L.n E) : L.gap E i ∈ Icc 0 E :=
  ⟨sub_nonneg.mpr (L.lt_n.mp hi),sub_le_self _ (L.pos i)⟩

lemma bill_sum (E : ℝ) (k : ℕ) : L.bill E k = ∑ i ∈ range k, L.gap E i := by
  simp [bill,pre,gap,sum_sub_distrib]

lemma eval_id (E : ℝ) : L.eval E id = L.mean E := (L.bill_sum _ _).symm

lemma moment_one (E : ℝ) : L.moment 1 E = L.mean E := by
  simpa [moment,act] using L.eval_id E

lemma padded (hk : L.n E ≤ k) :
    L.mean E = ∑ i ∈ range k, max (E-L.z i) 0 := by
  rw [mean,bill_sum]
  have h : ∀ i ∈ range (L.n E), L.gap E i = max (E-L.z i) 0 :=
    fun i hi => (max_eq_left (L.gap_mem (mem_range.mp hi)).1).symm
  rw [sum_congr rfl h]
  refine sum_subset (range_mono hk) ?_
  intro i _ hi
  rw [mem_range,not_lt,L.n_le] at hi
  exact max_eq_right (sub_nonpos.mpr hi.le)

lemma best (E : ℝ) (k : ℕ) : L.bill E k ≤ L.mean E := by
  rw [L.padded (le_max_left (L.n E) k),bill_sum]
  refine (sum_le_sum (g := fun i => max (E-L.z i) 0) fun i _ => le_max_left _ _).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right _ _)) fun i _ _ =>
    le_max_right _ _

lemma secant (E F : ℝ) : L.n E * (F-E) ≤ L.mean F - L.mean E := by
  have h := L.best F (L.n E)
  unfold mean bill at *
  linarith

lemma rise (he : E ≤ F) : L.mean E ≤ L.mean F := by
  have h := L.secant E F
  exact sub_nonneg.mp ((mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he)).trans h)

lemma cap (hc : 0 ≤ c) :
    L.eval E (fun x => min x c) = L.mean E - L.mean (E-c) := by
  rw [act,L.padded (L.n_mono (sub_le_self E hc)),mean,bill_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold gap
  rcases le_total (E-L.z i) c with h|h
  · rw [min_eq_left h,max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h,max_eq_left (by linarith)]
    ring

lemma tail (hc : 0 ≤ c) :
    L.eval E (fun x => max (x-c) 0) = L.mean (E-c) := by
  rw [act,L.padded (L.n_mono (sub_le_self E hc))]
  refine sum_congr rfl fun i _ => ?_
  unfold gap
  rw [sub_right_comm]

lemma support (E : ℝ) : ∃ T : Finset ℝ, (∀ x ∈ T, x ∈ Icc 0 E) ∧
    ∀ f g : ℝ → ℝ, (∀ x ∈ T, f x = g x) → L.eval E f = L.eval E g := by
  refine ⟨(range (L.n E)).image (L.gap E),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact L.gap_mem (mem_range.mp hi)
  · intro f g h
    exact sum_congr rfl (fun i hi => h _ (mem_image_of_mem _ hi))

end Ladder

def weyl : Ladder where
  z i := 4*((i:ℝ)+1)
  pos i := by positivity
  ordered := by intro i j h; dsimp; gcongr
  escapes E := by
    obtain ⟨i,hi⟩ := exists_nat_gt E
    exact ⟨i,by linarith [Nat.cast_nonneg (α := ℝ) i]⟩

lemma weyl_z (i : ℕ) : weyl.z i = 4*((i:ℝ)+1) := rfl

lemma weyl_pre (k : ℕ) : weyl.pre k = 2*k*(k+1:ℝ) := by
  induction k with
  | zero => simp [Ladder.pre_zero]
  | succ k ih =>
    rw [Ladder.pre_step,ih,weyl_z]
    push_cast
    ring

lemma weyl_n {E : ℝ} (he : 0 ≤ E) : weyl.n E ≤ E/4 ∧ E/4 < (weyl.n E : ℝ)+1 := by
  have h := weyl.edge E
  rw [weyl_z] at h
  refine ⟨?_,by linarith⟩
  generalize hn : weyl.n E = k
  cases k with
  | zero => rw [Nat.cast_zero]; positivity
  | succ j =>
    have hf := weyl.lt_n.mp (show j < weyl.n E by omega)
    rw [weyl_z] at hf
    push_cast
    linarith

lemma weyl_loss {E : ℝ} (he : 0 ≤ E) : 0 ≤ weyl.loss E ∧ weyl.loss E ≤ E/2 := by
  obtain ⟨h,h'⟩ := weyl_n he
  rw [Ladder.loss,Ladder.mean,Ladder.bill,weyl_pre]
  constructor
  · nlinarith only [sq_nonneg (E-4*(weyl.n E:ℝ)),Nat.cast_nonneg (α:=ℝ) (weyl.n E)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'.le)]

lemma weyl_best (E : ℝ) (k : ℕ) : k*E-2*k*(k+1:ℝ) ≤ weyl.mean E := by
  simpa only [Ladder.bill,weyl_pre] using weyl.best E k

lemma weyl_cap {E c : ℝ} (hc : 0 ≤ c) (h : c ≤ E) :
    c*(E/4-c/8-1) ≤ weyl.eval E (fun x => min x c) := by
  rw [weyl.cap hc]
  obtain ⟨h₁,h₂⟩ := weyl_n (sub_nonneg.mpr h)
  obtain ⟨h₃,h₄⟩ := weyl_n (show 0 ≤ E from hc.trans h)
  have f (T : ℝ) : weyl.mean T = T^2/8-T/2+
      2*(T/4-weyl.n T)*((weyl.n T:ℝ)+1-T/4) := by
    rw [Ladder.mean,Ladder.bill,weyl_pre]
    ring
  rw [f E,f (E-c)]
  by_cases hn : weyl.n E = weyl.n (E-c)
  · rw [hn] at h₄ ⊢
    nlinarith only [mul_nonneg hc (sub_nonneg.mpr h₄.le),sq_nonneg c]
  · have hh : (weyl.n (E-c):ℝ)+1 ≤ weyl.n E := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne (weyl.n_mono (sub_le_self E hc))
        (Ne.symm hn))
    have ht : 0 ≤ E/4-weyl.n E := sub_nonneg.mpr h₃
    have hu : 0 ≤ (weyl.n (E-c):ℝ)+1-(E-c)/4 := sub_nonneg.mpr h₂.le
    have hv : (weyl.n (E-c):ℝ)+1-(E-c)/4 ≤ c/4 := by linarith
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr h₄.le),hv,
      sq_nonneg ((weyl.n (E-c):ℝ)+1-(E-c)/4)]

end FlatContainers.Phase

