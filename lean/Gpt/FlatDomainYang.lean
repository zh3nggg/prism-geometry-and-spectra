import Prism.ContainerProof
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Order.Chebyshev

/-!
Derivation of the planar Yang inequality from coordinate identities.
Use the sum of the squares of the two coordinate matrices. The finite
correction below cancels exactly, including all eigenvalue ties.
-/
noncomputable section
namespace FlatContainers.Riesz
open Real Set

variable {a : ℕ → ℝ} {n : ℕ} {z : ℝ}

structure Coordinates (a : ℕ → ℝ) where
  C : ℕ → ℕ → ℝ
  positive : ∀ i j, 0 ≤ C i j
  symm : ∀ i j, C i j = C j i
  first : ∀ i, HasSum (fun j => (a (j+1)-a (i+1))*C i j) 2
  second : ∀ i, ∃ d : ℝ, HasSum (fun j => (a (j+1)-a (i+1))^2*C i j) d ∧ d ≤ 4*a (i+1)

def s (a : ℕ → ℝ) (z : ℝ) (i : ℕ) := max (z-a (i+1)) 0

def R₁ (a : ℕ → ℝ) (n : ℕ) (z : ℝ) := ∑ i ∈ Finset.range n, s a z i

def R₂ (a : ℕ → ℝ) (n : ℕ) (z : ℝ) := ∑ i ∈ Finset.range n, s a z i ^ 2

lemma s_nonneg (a : ℕ → ℝ) (z : ℝ) (i : ℕ) : 0 ≤ s a z i := le_max_right _ _

lemma s_identity (a : ℕ → ℝ) (z : ℝ) (i : ℕ) :
    s a z i * a (i+1) = z*s a z i - s a z i ^ 2 := by
  unfold s
  rcases le_total z (a (i+1)) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h)]
    ring

namespace Coordinates
variable (M : Coordinates a)

def correction (z : ℝ) (i j : ℕ) :=
  s a z i*s a z j*(a (j+1)-a (i+1))*M.C i j

lemma pair (z : ℝ) (i j : ℕ) :
    s a z i^2*((a (j+1)-a (i+1))*M.C i j) ≤
    s a z i*((a (j+1)-a (i+1))^2*M.C i j)+M.correction z i j := by
  unfold s correction s
  rcases le_total z (a (i+1)) with hi|hi
  · rw [max_eq_right (sub_nonpos.mpr hi)]
    simp
  rw [max_eq_left (sub_nonneg.mpr hi)]
  rcases le_total (a (j+1)) z with hj|hj
  · rw [max_eq_left (sub_nonneg.mpr hj)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr hj)]
    have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj))
      (mul_nonneg (sub_nonneg.mpr (hi.trans hj)) (M.positive i j))
    linarith only [hh]

lemma row (hz : ∀ j, n ≤ j → z ≤ a (j+1)) (i : ℕ) :
    6*s a z i^2 ≤ 4*z*s a z i + ∑ j ∈ Finset.range n, M.correction z i j := by
  have hc : HasSum (M.correction z i)
      (∑ j ∈ Finset.range n, M.correction z i j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hh := hz j (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))
    simp only [correction,s,max_eq_right (sub_nonpos.mpr hh),mul_zero,zero_mul]
  obtain ⟨d,hd,hd'⟩ := M.second i
  have h := hasSum_le (M.pair z i) ((M.first i).mul_left (s a z i^2))
    ((hd.mul_left (s a z i)).add hc)
  linarith only [h,mul_le_mul_of_nonneg_left hd' (s_nonneg a z i),s_identity a z i]

lemma cancel (n : ℕ) (z : ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, M.correction z i j) = 0 := by
  have hh : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, M.correction z i j) =
      -(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, M.correction z i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold correction
    rw [M.symm i j]
    ring
  linarith only [hh]

include M in
theorem yang (hz : ∀ j, n ≤ j → z ≤ a (j+1)) :
    6*R₂ a n z ≤ 4*z*R₁ a n z := by
  have hh := Finset.sum_le_sum (s := Finset.range n) (fun i _ => M.row hz i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,M.cancel,add_zero] at hh
  exact hh

end Coordinates
end FlatContainers.Riesz
