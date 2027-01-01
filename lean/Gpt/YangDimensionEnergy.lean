import Gpt.YangDimensionForm

/-!
A defect estimate for the Cheng–Yang functional. Here the functional
is scaled by twice the square of the number of entries. We retain the
quadratic discriminant in the one-step estimate.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

/-- The order and divergence hypotheses are not used in the convergence proof. -/
structure Feasible (c : ℝ) (a : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < a i
  good : ∀ n, yang c a n ≤ 0

def energy (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  (2+c)*prefixSum a n ^ 2 - 2*n*∑ i ∈ range n, (a i)^2

def spread (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  2*(1+c)*energy c a n - c*(2+c)*prefixSum a n ^ 2

def slopeError (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  2*n*a n-(2+c)*prefixSum a n

def shift (c : ℝ) := 2*(1+c)
def cost (c : ℝ) := shift c * (2+c)

theorem identity (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    spread c a n = slopeError c a n ^ 2 - 4*n*yang c a n := by
  rw [spread,slopeError,energy,yang_expansion]
  ring

theorem increment (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    n*energy c a (n+1) - (n+(2+c))*energy c a n =
      2*n*yang c a n - slopeError c a n ^ 2 + c*n*a n ^ 2 := by
  rw [energy,energy,prefixSum_succ,sum_range_succ,yang_expansion,slopeError]
  push_cast
  ring

namespace Feasible

variable (ha : Feasible c a)
include ha

lemma small (n : ℕ) : slopeError c a n ^ 2 ≤ spread c a n := by
  rw [identity]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4*n by positivity) (ha.good n)]

lemma spread_nonnegative (n : ℕ) : 0 ≤ spread c a n :=
  (sq_nonneg _).trans (ha.small n)

lemma bound_energy (hc : 0 < c) (n : ℕ) : 0 ≤ energy c a n := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2*(1+c) by positivity)
  have he := ha.spread_nonnegative n
  unfold spread at he
  exact le_trans (by positivity) (sub_nonneg.mp he)

lemma upper (hc : 0 < c) (n : ℕ) :
    n*a n ≤ (2+c)*prefixSum a n := by
  have hy := ha.good n
  rw [yang_expansion] at hy
  have hh : 0 ≤ (1+c)*∑ i ∈ range n, (a i)^2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (ha.pos n)
  linarith only [hh,hy]

lemma expense (hc : 0 < c) (n : ℕ) :
    c*(n:ℝ)^2*a n ^ 2 ≤ cost c*energy c a n := by
  have he := ha.spread_nonnegative n
  unfold spread at he
  have hh := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (ha.pos n).le)
    (ha.upper hc n) 2
  rw [cost,shift]
  linarith only [mul_le_mul_of_nonneg_left hh hc.le,
    mul_nonneg (show (0:ℝ) ≤ 2+c by positivity) he]

theorem recurrence (hc : 0 < c) (hn : 0 < n) :
    energy c a (n+1) + spread c a n/(2*n) ≤
      (1+(2+c)/n+cost c/(n:ℝ)^2)*energy c a n := by
  have hp : (0:ℝ) < n := by positivity
  have he : 2*energy c a (n+1)*(n:ℝ)^2 + n*spread c a n ≤
      2*((n:ℝ)^2+(2+c)*n+cost c)*energy c a n := by
    rw [identity]
    linarith only [ha.expense hc n,
      congrArg (fun y : ℝ => y*n) (increment c a n),
      mul_nonneg hp.le (sq_nonneg (slopeError c a n))]
  field_simp
  linarith only [he]

end Feasible

theorem feasible (ha : Admissible c a) : Feasible c a :=
  ⟨ha.pos,ha.inequalities⟩

end Energy

end FlatContainers.Yang
end
