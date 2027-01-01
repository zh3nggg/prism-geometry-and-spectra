import Gpt.YangDimensionShift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Centred comparisons with second-order cancellation.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {N : ℕ} {u K s : ℝ}

lemma increasing_from_zero {f : ℝ → ℝ} (hx : 0 ≤ x) (hu : x < 1)
    (h : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ y : ℝ, HasDerivAt f y t ∧ 0 ≤ y) :
    f 0 ≤ f x := by
  have hh (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) x) := h t ht.1 (ht.2.trans_lt hu)
  have he : DifferentiableOn ℝ f (Set.Icc (0:ℝ) x) := by
    intro t ht
    obtain ⟨_,hg,_⟩ := hh _ ht
    exact hg.differentiableAt.differentiableWithinAt
  have hd : MonotoneOn f (Set.Icc (0:ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) he.continuousOn (he.mono interior_subset)
    intro t ht
    obtain ⟨_,hg,hp⟩ := hh _ (interior_subset ht)
    rwa [hg.deriv]
  exact hd (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx

lemma symmetric_power (hx : 0 ≤ x) (hu : x < 1) (hs : 0 < s) (hv : s < 1) :
    (1+x)^(1+s) ≤ (1-x)^(1+s) + 2*(1+s)*x := by
  let f (z : ℝ) := (1-z)^(1+s) + 2*(1+s)*z - (1+z)^(1+s)
  have he : f 0 ≤ f x := by
    apply increasing_from_zero hx hu
    intro t ht ht'
    have h₁ := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := 1+s)
      (Or.inr (by linarith))
    have h₂ := ((hasDerivAt_id' t).const_add 1).rpow_const (p := 1+s)
      (Or.inr (by linarith))
    have hz := (h₁.add ((hasDerivAt_id' t).const_mul (2*(1+s)))).sub h₂
    refine ⟨_,hz,?_⟩
    rw [show (1:ℝ)+s-1 = s by ring]
    have hh : (1-t)^s + (1+t)^s ≤ 2 := by
      rcases ht.eq_or_lt with he|hl
      · simp [← he]; norm_num
      have ha := rpow_one_add_lt_one_add_mul_self
        (show (-1:ℝ) ≤ -t by linarith) (neg_ne_zero.mpr hl.ne') hs hv
      have hb := rpow_one_add_lt_one_add_mul_self
        (show (-1:ℝ) ≤ t by linarith) hl.ne' hs hv
      rw [← sub_eq_add_neg] at ha
      linarith only [ha,hb]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+s by positivity)]
  simpa [f,sub_nonneg] using he

def logRatio (z : ℝ) := Real.log (1+z) - Real.log (1-z)

lemma logRatio_deriv (hx : 0 ≤ x) (hu : x < 1) :
    HasDerivAt logRatio (2/(1-x^2)) x := by
  have ha := ((hasDerivAt_id' x).const_add 1).log (by dsimp; positivity)
  have hb := ((hasDerivAt_id' x).const_sub 1).log (by dsimp; linarith)
  have hp : 0 < 1-x := by linarith
  convert! ha.sub hb using 1
  rw [show (1:ℝ)-x^2 = (1+x)*(1-x) by ring]
  field_simp
  ring

lemma odd_power (hx : 0 ≤ x) (hu : x < 1) (hs : 0 < s) (hv : s ≤ 1) :
    (1+s*x)/(1-s*x) ≤ ((1+x)/(1-x))^s := by
  have hsmall (t : ℝ) (ht : 0 ≤ t) := mul_le_of_le_one_left ht hv
  let f (z : ℝ) := s*logRatio z - logRatio (s*z)
  have he : f 0 ≤ f x := by
    apply increasing_from_zero hx hu
    intro t ht ht'
    have hlt := (hsmall t ht).trans_lt ht'
    have ha := (logRatio_deriv ht ht').const_mul s
    have hb := (logRatio_deriv (mul_nonneg hs.le ht) hlt).comp t ((hasDerivAt_id' t).const_mul s)
    refine ⟨_,ha.sub hb,?_⟩
    rw [sub_nonneg,mul_one,mul_comm _ s]
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact div_le_div_of_nonneg_left (by norm_num)
      (by nlinarith only [ht,ht']) (sub_le_sub_left (pow_le_pow_left₀
        (mul_nonneg hs.le ht) (hsmall t ht) 2) _)
  have hz : logRatio (s*x) ≤ s*logRatio x := by
    simpa [f,logRatio,sub_nonneg] using he
  have hp := sub_pos.mpr ((hsmall x hx).trans_lt hu)
  have hq := sub_pos.mpr hu
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_div (by positivity) hp.ne',Real.log_div (by positivity) hq.ne']
  exact hz

end Certificate

end FlatContainers.Yang
end
