import Gpt.YangDimensionForm

/-!
A piecewise linear storage function for steps with zero Yang defects.
The moving index is only used to truncate a locally finite sum.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Fold

variable {h z w : ℝ}

def ramp (z h : ℝ) (i : ℕ) := max (z - i*h) 0

def stock (z h : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (ramp z h i + ramp (-z) h (i+1))

lemma stock_nonneg (z h : ℝ) (n : ℕ) : 0 ≤ stock z h n :=
  sum_nonneg fun _ _ => add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma ramp_anti {u : ℝ} (hh : h ≤ u) (z : ℝ) (i : ℕ) :
    ramp z u i ≤ ramp z h i :=
  max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg i)) _) le_rfl

lemma stock_anti {u : ℝ} (hh : h ≤ u) (z : ℝ) (n : ℕ) :
    stock z u n ≤ stock z h n :=
  sum_le_sum fun i _ => add_le_add (ramp_anti hh z i) (ramp_anti hh (-z) (i+1))

lemma reflect (z h : ℝ) (n : ℕ) :
    stock (-(z+h)) h n = stock z h n := by
  apply sum_congr rfl
  intro i _
  unfold ramp
  push_cast
  rw [show -(z+h) - ↑i*h = -z - ((i:ℝ)+1)*h by ring,
      show - -(z+h) - ((i:ℝ)+1)*h = z - ↑i*h by ring, add_comm]

lemma saturated (hh : 0 ≤ h) (hz : |z| ≤ n*h) :
    stock z h (n+1) = stock z h n := by
  unfold stock
  rw [sum_range_succ]
  have h₁ : ramp z h n = 0 := max_eq_right (sub_nonpos.mpr ((le_abs_self z).trans hz))
  have h₂ : ramp (-z) h (n+1) = 0 := by
    refine max_eq_right (sub_nonpos.mpr ?_)
    push_cast
    linarith only [hh,hz, neg_le_abs z]
  simp [h₁,h₂]

lemma shift (z h : ℝ) (n : ℕ) :
    stock z h n - stock (-z) h n =
      z - (ramp z h n - ramp (-z) h n) := by
  induction n with
  | zero =>
    simp only [stock,range_zero,sum_empty,ramp,Nat.cast_zero,zero_mul,sub_zero]
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz,max_eq_left (neg_nonneg.mpr hz)]
      ring
    · rw [max_eq_left hz,max_eq_right (neg_nonpos.mpr hz)]
      ring
  | succ n ih =>
    unfold stock at ih ⊢
    simp only [neg_neg] at ih ⊢
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih]

lemma carry (hz : |z| ≤ n*h) (hh : 0 ≤ h) :
    |z+h| ≤ ((n+1:ℕ):ℝ)*h := by
  refine (abs_add_le z h).trans ?_
  rw [abs_of_nonneg hh]
  push_cast
  linarith only [hz]

lemma increment (hh : 0 ≤ h) (hz : |z| ≤ n*h) :
    stock (z+h) h (n+1) = stock z h n + (z+h) := by
  have hw := carry hz hh
  have h₁ : ramp (z+h) h (n+1) = 0 :=
    max_eq_right (sub_nonpos.mpr ((le_abs_self _).trans hw))
  have h₂ : ramp (-(z+h)) h (n+1) = 0 :=
    max_eq_right (sub_nonpos.mpr ((neg_le_abs _).trans hw))
  have he := shift (z+h) h (n+1)
  rw [reflect,saturated hh hz,h₁,h₂] at he
  linarith only [he]

end Fold

end FlatContainers.Yang
end
