import Gpt.FlatDomainYang
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Differentiation at the thresholds is included. This avoids any assumption
of simplicity, regular levels or separation of spectral clusters.
-/
noncomputable section
namespace FlatContainers.Riesz
open Real Set Filter Topology

lemma hinge (b z : ℝ) :
    HasDerivAt (fun x => max (x-b) 0 ^ 2) (2*max (z-b) 0) z := by
  have hd (x : ℝ) : HasDerivAt (fun x => (x-b)^2) (2*(x-b)) x := by
    simpa using ((hasDerivAt_id' x).sub_const b).fun_pow 2
  rcases lt_trichotomy z b with h|rfl|h
  · rw [max_eq_right (sub_nonpos.mpr h.le),mul_zero]
    apply (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt hx))]
    norm_num
  · simp only [sub_self,max_self,mul_zero]
    have hl : HasDerivWithinAt (fun x => max (x-z) 0 ^ 2) 0 (Iic z) z := by
      refine (hasDerivAt_const z (0:ℝ)).hasDerivWithinAt.congr_of_mem ?_ self_mem_Iic
      intro x hx
      rw [max_eq_right (sub_nonpos.mpr hx)]
      norm_num
    have hr : HasDerivWithinAt (fun x => max (x-z) 0 ^ 2) 0 (Ici z) z := by
      have hh := hd z
      rw [sub_self,mul_zero] at hh
      refine hh.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
      intro x hx
      rw [max_eq_left (sub_nonneg.mpr hx)]
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using hl.union hr
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    apply (hd z).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hx))]

variable {a : ℕ → ℝ} {n : ℕ} {u z : ℝ}

lemma R₂_deriv (a : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (R₂ a n) (2*R₁ a n z) z := by
  unfold R₁ R₂
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (A := fun i z => s a z i ^ 2)
    (fun i _ => hinge (a (i+1)) z)

def normalized (a : ℕ → ℝ) (n : ℕ) (z : ℝ) := R₂ a n z / z^3

lemma normalized_deriv (a : ℕ → ℝ) (n : ℕ) (hz : 0 < z) :
    HasDerivAt (normalized a n)
      ((2*z*R₁ a n z-3*R₂ a n z)/z^4) z := by
  have h := (R₂_deriv a n z).fun_div ((hasDerivAt_id' z).fun_pow 3) (by positivity)
  refine h.congr_deriv ?_
  norm_num
  field_simp

theorem normalized_mono (M : Coordinates a) (hu : 0 < u)
    (ha : ∀ i, n ≤ i → a n ≤ a (i+1)) :
    MonotoneOn (normalized a n) (Icc u (a n)) := by
  have hz {x : ℝ} (hx : x ∈ Icc u (a n)) := hu.trans_le hx.1
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (normalized_deriv a n (hz hx)).continuousAt.continuousWithinAt)
    (fun x hx => (normalized_deriv a n (hz (interior_subset hx))).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  rw [(normalized_deriv a n (hz hx')).deriv]
  refine div_nonneg ?_ (by positivity)
  have hy := M.yang (n := n) (z := x) (fun i hi => hx'.2.trans (ha i hi))
  linarith only [hy]

end FlatContainers.Riesz
