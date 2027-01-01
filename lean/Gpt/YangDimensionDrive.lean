import Gpt.YangDimensionLadder

/-! Reconstruction from prescribed linear residuals. -/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

def update (c : ℝ) (u : ℕ → ℝ) (n : ℕ) (v : ℝ × ℝ) :=
  ((2+c)*v.2-u (n+1))/(n+1) - v.1

def state (c : ℝ) (u : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | n+1 =>
      let v := state c u n
      (update c u n v, v.2 + update c u n v)

def solve (c : ℝ) (u : ℕ → ℝ) (n : ℕ) := (state c u n).1

@[simp] lemma solve_zero (c : ℝ) (u : ℕ → ℝ) : solve c u 0 = 1 := rfl

lemma state_sum (c : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    (state c u n).2 = prefixSum (solve c u) (n+1) := by
  induction n with
  | zero => simp [prefixSum,solve,state]
  | succ n ih =>
    rw [prefixSum_succ,← ih]
    rfl

lemma solve_next (c : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    solve c u (n+1) =
    ((2+c)*prefixSum (solve c u) (n+1)-u (n+1))/(n+1)-solve c u n := by
  rw [← state_sum]
  rfl

lemma solves (c : ℝ) (u : ℕ → ℝ) (h0 : u 0 = 0) (n : ℕ) :
    residual c (solve c u) n = u n := by
  cases n with
  | zero => rw [residual_zero,h0]
  | succ n =>
    rw [residual,Nat.add_sub_cancel,solve_next,sub_add_cancel,Nat.cast_succ,
      mul_div_cancel₀ _ (by positivity)]
    ring

lemma agree_until (h0 : a 0 = b 0)
    (hu : ∀ i ≤ n, residual c a i = residual c b i) :
    a n = b n ∧ prefixSum a (n+1) = prefixSum b (n+1) := by
  induction n with
  | zero => simp [prefixSum,h0]
  | succ n ih =>
    obtain ⟨he,hs⟩ := ih (fun i hi => hu i (by omega))
    have hh := hu (n+1) le_rfl
    rw [residual,residual,Nat.add_sub_cancel,he,hs] at hh
    have hz : a (n+1) = b (n+1) := by
      apply mul_left_cancel₀ (show (↑(n+1:ℕ):ℝ) ≠ 0 by positivity)
      linarith only [hh]
    exact ⟨hz,by rw [prefixSum_succ,prefixSum_succ b,hs,hz]⟩

lemma solve_flat (c : ℝ) : solve c 0 = ladder c := by
  funext n
  exact (agree_until (c := c) (by simp) (n := n) (fun i _ => by
    rw [solves c 0 rfl,ladder_residual]; rfl)).1

lemma solve_continuousAt {u : ℝ → ℕ → ℝ} (hu : ∀ i, ContinuousAt (fun y => u y i) x)
    (c : ℝ) (n : ℕ) : ContinuousAt (fun y => solve c (u y) n) x := by
  have hs : ContinuousAt (fun y => state c (u y) n) x := by
    induction n with
    | zero => exact continuousAt_const
    | succ n ih =>
      have ht : ContinuousAt (fun y => update c (u y) n (state c (u y) n)) x :=
        (((continuousAt_const.mul ih.snd).sub (hu _)).div_const _).sub ih.fst
      exact ht.prodMk (ih.snd.add ht)
  exact hs.fst

theorem positive_tail (hc : 0 < c) (hu : ∀ i ≥ m, residual c a i = 0)
    (he : ∀ i ≤ m+1, 0 < jump a i) :
    ∀ i, 0 < jump a i := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => exact he 0 (by omega)
  | one => exact he 1 (by omega)
  | more n h₀ h₁ =>
    by_cases hn : n < m
    · exact he _ (by omega)
    have h := second_difference c a n
    rw [hu n (by omega),hu (n+1) (by omega),hu (n+2) (by omega)] at h
    apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ n+2 by positivity)
    linarith only [h,mul_pos hc h₁,mul_nonneg (Nat.cast_nonneg n) h₀.le]

lemma equal_outside (hc : 0 < c) (hu : ∀ i ≥ m, residual c a i = 0)
    (he : ∀ i, 0 < jump a i) : Tendsto a atTop atTop := by
  let f (i : ℕ) := (i+1:ℝ)*jump a (i+1)
  have hp (i : ℕ) : 0 < f i := mul_pos (by positivity) (he _)
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image (range (m+2)) f
    (nonempty_range_iff.mpr (by omega))
  apply harmonic_growth (hp k)
  intro i
  rw [div_le_iff₀ (by positivity),mul_comm (a _ - a _)]
  change f k ≤ f i
  induction i using Nat.twoStepInduction with
  | zero => exact hk _ (mem_range.mpr (by omega))
  | one => exact hk _ (mem_range.mpr (by omega))
  | more n h₀ _ =>
    by_cases hn : n < m
    · exact hk _ (mem_range.mpr (by omega))
    have h := second_difference c a (n+1)
    rw [hu (n+1) (by omega),hu (n+1+1) (by omega),hu (n+1+2) (by omega)] at h
    apply h₀.trans
    unfold f
    push_cast at h ⊢
    linarith only [h,mul_pos hc (he (n+1+1))]

end FlatContainers.Yang
end
