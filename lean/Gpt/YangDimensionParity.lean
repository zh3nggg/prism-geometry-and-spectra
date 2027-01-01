import Gpt.YangDimensionWeight

/-!
For c < 1 the derivative of the weighted gaps changes sign at each step.
Its negative part, normalized by the gap, diverges on the odd subsequence.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

theorem tilt_alternates (hc : 0 < c) (hu : c < 1) (k : ℕ) :
    0 < tilt c (2*k) ∧ tilt c (2*k+1) < 0 := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,tilt_zero,tilt_one]
    exact ⟨hc,mul_neg_of_pos_of_neg hc (sub_neg.mpr hu)⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    have h₀ : 0 < tilt c (2*k+2) := by
      apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ ↑(2*k:ℕ)+2 by positivity)
      rw [tilt_rec]
      exact add_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hu) ih.2)
        (mul_pos (by positivity) ih.1)
    refine ⟨h₀,?_⟩
    rw [show 2*k+2+1=2*k+1+2 by omega]
    apply neg_of_mul_neg_right _ (show (0:ℝ) ≤ ↑(2*k+1:ℕ)+2 by positivity)
    rw [tilt_rec]
    exact add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hu) h₀)
      (mul_neg_of_pos_of_neg (by positivity) ih.2)

def deficit (c : ℝ) (n : ℕ) := -tilt c n / gap c n

lemma deficit_pos (hc : 0 < c) (ht : tilt c n < 0) : 0 < deficit c n :=
  div_pos (neg_pos.mpr ht) (gap_pos hc _)

lemma deficit_step (hc : 0 < c) (hu : c < 1)
    (ht : tilt c n < 0) (ht' : 0 < tilt c (n+1)) :
    (n+1)*deficit c n ≤ (n+c)*deficit c (n+2) := by
  have hd : gap c (n+1) < gap c n := by
    unfold tilt at ht
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n+1 by positivity)
    linarith only [ht,gap_pos hc n]
  have hb : (n+2)*gap c (n+2) ≤ (n+c)*gap c n := by
    linarith only [gap_rec c n,mul_lt_mul_of_pos_left hd hc]
  have hv : (n+1)*(-tilt c n) ≤ (n+2)*(-tilt c (n+2)) := by
    linarith only [tilt_rec c n,mul_neg_of_neg_of_pos (sub_neg.mpr hu) ht']
  have hh : 0 < -tilt c (n+2) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by positivity) (neg_pos.mpr ht)) hv)
      (by positivity)
  rw [deficit,deficit,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (gap_pos hc _) (gap_pos hc _)]
  linarith only [mul_le_mul_of_nonneg_right hv (gap_pos hc (n+2)).le,
    mul_le_mul_of_nonneg_left hb hh.le]

@[simp] lemma deficit_one (hc : 0 < c) : deficit c 1 = 1-c := by
  rw [deficit,tilt_one,show gap c 1 = c by simp [gap],div_eq_iff hc.ne']
  ring

lemma odd_growth (hc : 0 < c) (hu : c < 1) (k : ℕ) :
    1-c ≤ deficit c (2*k+1) ∧
    ((1-c)^2/2)/(k+1) ≤ deficit c (2*(k+1)+1) - deficit c (2*k+1) := by
  have step (i : ℕ) :
      0 ≤ deficit c (2*(i+1)+1) - deficit c (2*i+1) ∧
      (1-c)*deficit c (2*i+1) ≤
        (2*(i+1:ℝ)) * (deficit c (2*(i+1)+1) - deficit c (2*i+1)) := by
    have h₀ := (tilt_alternates hc hu i).2
    have h₁ := (tilt_alternates hc hu (i+1)).1
    rw [Nat.mul_succ] at h₁
    have h := deficit_step hc hu h₀ h₁
    push_cast at h
    rw [Nat.mul_succ]
    have hp := mul_pos (sub_pos.mpr hu) (deficit_pos hc h₀)
    have hx : 0 ≤ deficit c (2*i+1+2) - deficit c (2*i+1) := by
      apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2*i+1+c by positivity)
      linarith only [hp,h]
    refine ⟨hx,?_⟩
    linarith only [h,mul_nonneg (sub_nonneg.mpr hu.le) hx]
  have hm : Monotone (fun i => deficit c (2*i+1)) :=
    monotone_nat_of_le_succ (fun i => sub_nonneg.mp (step i).1)
  have he : 1-c ≤ deficit c (2*k+1) := by
    simpa only [Nat.mul_zero,deficit_one hc] using hm (Nat.zero_le k)
  refine ⟨he,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [(step k).2,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu.le)]

theorem odd_diverges (hc : 0 < c) (hu : c < 1) :
    Tendsto (fun k : ℕ => deficit c (2*k+1)) atTop atTop := by
  apply harmonic_growth (x := (1-c)^2/2)
  · exact div_pos (sq_pos_of_pos (sub_pos.mpr hu)) (by norm_num)
  exact fun k => (odd_growth hc hu k).2

end FlatContainers.Yang
end
