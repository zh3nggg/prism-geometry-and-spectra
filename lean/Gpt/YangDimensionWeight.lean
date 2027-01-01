import Gpt.YangDimensionLadder
import Mathlib.Topology.Order.Compact

/-!
A positive adjoint to the reference recurrence. Compactness makes the
continued fraction construction independent of analytic moment formulas.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

open Set

def guard (c : ℝ) (u : ℕ → ℝ) :=
  ∀ i : ℕ, u i ≤ 1 ∧ i+1 ≤ (i+3+c)*u i

def matched (c : ℝ) (u : ℕ → ℝ) (i : ℕ) :=
  u i * (2+c+(i+1)*u (i+1)) = i+1

lemma backward_interval (hc : 0 < c) (n : ℕ)
    (hu : x ≤ 1) (hl : (n:ℝ)+2 ≤ (n+4+c)*x) :
    let y := ((n:ℝ)+1)/(2+c+(n+1)*x)
    y < 1 ∧ (n:ℝ)+1 ≤ (n+3+c)*y ∧ y*(2+c+(n+1)*x) = n+1 := by
  dsimp only
  have ht := Nat.cast_nonneg (α := ℝ) n
  have hx : 0 < x := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hl)
    (by positivity)
  have he : 0 < 2+c+(n+1)*x := by positivity
  have h₀ : (n:ℝ)+1 < 2+c+(n+1)*x := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n+4+c by positivity)
    linarith only [mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ n+1 by positivity),
      hc,sq_nonneg c]
  refine ⟨(div_lt_one he).2 h₀,?_,div_mul_cancel₀ _ he.ne'⟩
  rw [← mul_div_assoc,le_div_iff₀ he,mul_comm (↑n + 3 + c)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ n+1 by positivity)]

lemma extend_interval (hc : 0 < c) (k m : ℕ) :
    ∃ u, guard c u ∧ ∀ i, m ≤ i → i < m+k → matched c u i := by
  induction k generalizing m with
  | zero =>
    exact ⟨fun _ => 1, fun i => ⟨le_rfl,by linarith⟩,fun i hi hi' => by omega⟩
  | succ k ih =>
    obtain ⟨u,hu,hu'⟩ := ih (m+1)
    have h := backward_interval hc m (hu (m+1)).1 (by
      have hh := (hu (m+1)).2
      push_cast at hh
      linarith only [hh])
    let y := ((m:ℝ)+1)/(2+c+(m+1)*u (m+1))
    refine ⟨Function.update u m y,?_,?_⟩
    · intro i
      by_cases hi : i = m
      · subst i
        rw [Function.update_self]
        exact ⟨h.1.le,h.2.1⟩
      rw [Function.update_of_ne hi]
      exact hu i
    · intro i hi hj
      unfold matched
      rw [Function.update_of_ne (show i+1 ≠ m by omega)]
      by_cases h' : i = m
      · subst i
        rw [Function.update_self]
        exact h.2.2
      rw [Function.update_of_ne h']
      exact hu' i (by omega) (by omega)

lemma guard.pos (hc : 0 < c) {u : ℕ → ℝ} (hu : guard c u) (n : ℕ) : 0 < u n :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (hu n).2) (by positivity)

lemma continued_fraction (hc : 0 < c) :
    ∃ u, guard c u ∧ ∀ i, matched c u i := by
  let T (k : ℕ) : Set (ℕ → ℝ) :=
    {u | guard c u ∧ ∀ i, i < k → matched c u i}
  have closed (k : ℕ) : IsClosed (T k) := by
    change IsClosed ({u : ℕ → ℝ | ∀ i : ℕ, u i ≤ 1 ∧ i+1 ≤ (i+3+c)*u i} ∩
      {u : ℕ → ℝ | ∀ i, i < k → matched c u i})
    simp only [Set.ofPred_forall,Set.ofPred_and]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun i => ?_)
    · refine IsClosed.inter (isClosed_le (continuous_apply i) continuous_const) ?_
      exact isClosed_le continuous_const (continuous_const.mul (continuous_apply i))
    · apply isClosed_iInter
      intro _
      unfold matched
      exact isClosed_eq ((continuous_apply i).mul
        (continuous_const.add (continuous_const.mul (continuous_apply (i+1))))) continuous_const
  have sub : T 0 ⊆ Set.Icc (0 : ℕ → ℝ) 1 :=
    fun _ hu => ⟨fun i => (guard.pos hc hu.1 i).le,fun i => (hu.1 i).1⟩
  have compact := isCompact_Icc.of_isClosed_subset (closed 0) sub
  have ne (k : ℕ) : (T k).Nonempty := by
    obtain ⟨u,h,h'⟩ := extend_interval hc k 0
    exact ⟨u,h,fun i hi => h' i (Nat.zero_le _) (by omega)⟩
  have dec (k : ℕ) : T (k+1) ⊆ T k :=
    fun _ hu => ⟨hu.1,fun i hi => hu.2 i (by omega)⟩
  obtain ⟨u,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T dec ne compact closed
  have hh := Set.mem_iInter.mp h
  exact ⟨u,(hh 0).1,fun i => (hh (i+1)).2 i (by omega)⟩

structure Weight (c : ℝ) where
  q : ℕ → ℝ
  start : q 0 = 1
  pos : ∀ i, 0 < q i
  drop : ∀ i, q (i+1) < q i
  relation : ∀ i : ℕ, (i+1)*(q i - q (i+2)) = (2+c)*q (i+1)

theorem weight_exists (hc : 0 < c) : Nonempty (Weight c) := by
  obtain ⟨u,hu,hu'⟩ := continued_fraction hc
  let q (n : ℕ) := ∏ i ∈ Finset.range n, u i
  have hpos (n : ℕ) : 0 < q n := prod_pos fun i _ => guard.pos hc hu i
  have hstep (n : ℕ) : q (n+1) = q n * u n := prod_range_succ _ _
  refine ⟨q,by simp [q],hpos,?_,?_⟩
  · intro i
    have h := backward_interval hc i (hu (i+1)).1 (by
      have hh := (hu (i+1)).2
      push_cast at hh
      linarith only [hh])
    have hp := guard.pos hc hu (i+1)
    have h₀ : u i = ((i:ℝ)+1)/(2+c+(i+1)*u (i+1)) :=
      (eq_div_iff (by positivity)).mpr (hu' i)
    rw [hstep,h₀]
    exact mul_lt_of_lt_one_right (hpos i) h.1
  · intro i
    rw [hstep (i+1),hstep i]
    have h := hu' i
    unfold matched at h
    linarith only [congrArg (fun y : ℝ => y*q i) h]

end FlatContainers.Yang
end
