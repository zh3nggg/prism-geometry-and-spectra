import Gpt.YangDimensionChecks

/-!
Each accepted list yields a genuinely feasible infinite completion.
The entries after the supplied prefix can be kept constant.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Arithmetic

open Energy Certificate

variable {d i p A U z S T C D H t : ℕ} {l : List ℕ}

def squares (a : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, (a j)^2

lemma squares_next (a : ℕ → ℝ) (i : ℕ) : squares a (i+1) = squares a i + (a i)^2 :=
  sum_range_succ _ _

def appendConstant (a : ℕ → ℝ) (i : ℕ) (x : ℝ) (j : ℕ) :=
  if j < i then a j else x

lemma append_first (a : ℕ → ℝ) (x : ℝ) :
    prefixSum (appendConstant a i x) i = prefixSum a i ∧
      squares (appendConstant a i x) i = squares a i := by
  constructor <;> apply sum_congr rfl <;> intro j hj <;> simp [appendConstant,mem_range.mp hj]

lemma append_good (ha : Relaxed c a) (hi : 0 < i) (hx : a (i-1) ≤ x)
    (hy : i*x^2 - (2+c)*x*prefixSum a i + (1+c)*squares a i ≤ 0) :
    Relaxed c (appendConstant a i x) := by
  have hh (j : ℕ) (hj : i ≤ j) : appendConstant a i x j = x := by
    simp [appendConstant,not_lt.mpr hj]
  have hl (j : ℕ) (hj : j < i) : appendConstant a i x j = a j := by
    simp [appendConstant,hj]
  refine ⟨(hl 0 hi).trans ha.start,monotone_nat_of_le_succ ?_,?_⟩
  · intro j
    rcases lt_or_ge j i with hj | hj
    · rw [hl _ hj]
      rcases lt_or_ge (j+1) i with hv|hv
      · rw [hl _ hv]
        exact ha.mono (Nat.le_succ j)
      rw [hh _ hv]
      exact (ha.mono (show j ≤ i-1 by omega)).trans hx
    rw [hh _ hj,hh _ (by omega)]
  intro j
  rcases lt_or_ge j i with hj | hj
  · rw [← Window.cost_eq,hl _ hj,Window.cost_congr
      (fun _ hk => hl _ (hk.trans hj)),Window.cost_eq]
    exact ha.inequalities _
  induction j,hj using Nat.le_induction with
  | base =>
    obtain ⟨he,hf⟩ := append_first (i := i) a x
    rw [yang_expansion,hh _ le_rfl,he]
    unfold squares at hf hy
    rwa [hf]
  | succ k hk ih =>
    rw [yang_succ,jump,hh _ (by omega),hh _ hk,sub_self,zero_mul,sub_zero]
    exact ih

def Tracks (d S i p A U : ℕ) (a : ℕ → ℝ) :=
  Relaxed (4/d) a ∧ a (i-1) = p/(S:ℝ) ∧
    prefixSum a i = A/(S:ℝ) ∧ squares a i = U/(S:ℝ)^2

lemma step (hd : 0 < d) (hs : 0 < S) (hi : 0 < i)
    (ha : Tracks d S i p A U a) (hp : p ≤ z)
    (hy : d*i*z*z + (d+4)*U ≤ (2*d+4)*A*z) :
    Tracks d S (i+1) z (A+z) (U+z*z) (appendConstant a i (z/(S:ℝ))) := by
  obtain ⟨hg,he,hf,hk⟩ := ha
  have hh : appendConstant a i (z/(S:ℝ)) i = z/(S:ℝ) := by simp [appendConstant]
  obtain ⟨ha,hb⟩ := append_first (i := i) a (z/(S:ℝ))
  refine ⟨append_good hg hi ?_ ?_,hh,?_,?_⟩
  · rw [he]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  · rw [hf,hk]
    have ht : (d:ℝ)*i*z*z + (d+4)*U ≤ (2*d+4:ℝ)*A*z := by exact_mod_cast hy
    field_simp
    linarith only [ht]
  · rw [prefixSum_succ,hh,ha,hf,Nat.cast_add,add_div]
  rw [squares_next,hh,hb,hk,Nat.cast_add,Nat.cast_mul,add_div,div_pow,sq (z:ℝ)]

lemma take_entries (hd : 0 < d) (hs : 0 < S) (hi : 0 < i)
    (ha : Tracks d S i p A U a) (hc : primal d T i p A U l = true) :
    ∃ b, Relaxed (4/d) b ∧ T/(S:ℝ) ≤ prefixSum b (i+l.length) := by
  induction l generalizing i p A U a with
  | nil =>
    simp only [primal,decide_eq_true_eq] at hc
    refine ⟨a,ha.1,?_⟩
    rw [List.length_nil,Nat.add_zero,ha.2.2.1]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  | cons z l ih =>
    simp only [primal,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [List.length_cons,show i+(l.length+1) = i+1+l.length by omega]
    exact ih (Nat.succ_pos i) (step hd hs hi ha hc.1.1 hc.1.2) hc.2

theorem primal_sound (hd : 0 < d) (hs : 0 < S)
    (hc : primal d T 1 S S (S*S) l = true) :
    ∃ b, Relaxed (4/d) b ∧ T/(S:ℝ) ≤ prefixSum b (1+l.length) := by
  have ha : Relaxed (4/d) (fun _ => 1) :=
    ⟨rfl,monotone_const,fun i => by simp [yang]⟩
  have h₀ : Tracks d S 1 S S (S*S) (fun _ => 1) := by
    refine ⟨ha,?_⟩
    simp [prefixSum,squares,show (S:ℝ) ≠ 0 by positivity,sq]
  exact take_entries hd hs one_pos h₀ hc

end Arithmetic

end FlatContainers.Yang
end
