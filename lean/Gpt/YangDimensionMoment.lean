import Gpt.YangDimensionCut
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
The normalized quadratic Riesz mean of a finite prefix is strictly
increasing up to the next level. The proof uses the Yang polynomial
on each open spectral gap, with no derivative at a knot needed.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Window

open Energy

variable {t u z : ℝ}

def exponent (c : ℝ) := 2+2/c

def riesz (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range n, (max (t-a i) 0)^2

def mean (c : ℝ) (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  riesz a n t / t ^ exponent c

def quad (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  n*t^2 - 2*prefixSum a n*t + ∑ i ∈ range n, a i^2

lemma quad_step (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    quad a (n+1) t = quad a n t + (t-a n)^2 := by
  unfold quad
  rw [prefixSum_succ,sum_range_succ]
  push_cast
  ring

lemma riesz_step (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    riesz a (n+1) t = riesz a n t + (max (t-a n) 0)^2 :=
  sum_range_succ _ _

lemma inside (h : ∀ i < n, a i ≤ t) : riesz a n t = quad a n t := by
  induction n with
  | zero => simp [riesz,quad,prefixSum]
  | succ n ih =>
    rw [riesz_step,quad_step,ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi)),
      max_eq_left (sub_nonneg.mpr (h _ (Nat.lt_succ_self _)))]

lemma quad_deriv (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (quad a n) (2*n*t-2*prefixSum a n) t := by
  have hh := ((((hasDerivAt_id' t).pow 2).const_mul (n:ℝ)).sub
    ((hasDerivAt_id' t).const_mul (2*prefixSum a n))).add_const (∑ i ∈ range n, a i^2)
  convert! hh using 1
  push_cast
  ring

lemma differentiable (a : ℕ → ℝ) (n : ℕ) (c : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => quad a n x / x ^ exponent c)
      (((2*n*t-2*prefixSum a n)*(t ^ exponent c) -
        quad a n t*(exponent c * t ^ (exponent c - 1))) / (t ^ exponent c)^2) t := by
  exact (quad_deriv a n t).div (Real.hasDerivAt_rpow_const (Or.inl ht.ne')) (by positivity)

lemma rising (hc : 0 < c) (ht : 0 < t) (hy : cost c a n t < 0) :
    0 < deriv (fun x => quad a n x / x ^ exponent c) t := by
  rw [(differentiable a n c ht).deriv]
  apply div_pos _ (by positivity)
  have he : (2*n*t-2*prefixSum a n)*t - quad a n t * exponent c =
      -(2/c)*cost c a n t := by
    rw [quad,exponent,expansion]
    field_simp
    ring
  have hh : 0 < t ^ (exponent c-1) := by positivity
  have hs : t ^ exponent c = t ^ (exponent c-1)*t := by
    rw [← Real.rpow_add_one ht.ne',sub_add_cancel]
  rw [hs]
  have hw := mul_pos hh (mul_pos_of_neg_of_neg
    (show -(2/c) < 0 by exact neg_neg_of_pos (by positivity)) hy)
  rw [← he] at hw
  linarith only [hw]

lemma high (hc : 0 < c) (ha : Relaxed c a) (n : ℕ) :
    StrictMonoOn (mean c a (n+1)) (Set.Icc (a n) (a (n+1))) := by
  have hs : StrictMonoOn (fun x => quad a (n+1) x / x ^ exponent c)
      (Set.Icc (a n) (a (n+1))) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun _ hx =>
        (differentiable a (n+1) c ((ha.pos n).trans_le hx.1)).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro x hx
    exact rising hc ((ha.pos n).trans hx.1) (interior_neg ha hx.1 hx.2)
  intro x hx y hy hxy
  unfold mean
  rw [inside (fun _ hi => (ha.mono (Nat.le_of_lt_succ hi)).trans hx.1),
    inside (fun _ hi => (ha.mono (Nat.le_of_lt_succ hi)).trans hy.1)]
  exact hs hx hy hxy

lemma below (c : ℝ) (ht : t ≤ a n) : mean c a (n+1) t = mean c a n t := by
  simp [mean,riesz_step,max_eq_right (sub_nonpos.mpr ht)]

theorem increasing (hc : 0 < c) (ha : Relaxed c a) (n : ℕ) :
    StrictMonoOn (mean c a n) (Set.Icc 1 (a n)) := by
  induction n with
  | zero =>
    rw [ha.start]
    intro x hx y hy hxy
    exact (hxy.not_ge (hy.2.trans hx.1)).elim
  | succ n ih =>
    intro x hx y hy hxy
    rcases le_total (a n) x with h | h
    · exact high hc ha n ⟨h,hx.2⟩ ⟨h.trans hxy.le,hy.2⟩ hxy
    rcases le_total y (a n) with k | k
    · rw [below c h,below c k]
      exact ih ⟨hx.1,h⟩ ⟨hy.1,k⟩ hxy
    rcases h.eq_or_lt with he | h
    · exact high hc ha n ⟨he.ge,hx.2⟩ ⟨k,hy.2⟩ hxy
    refine lt_of_lt_of_le (b := mean c a (n+1) (a n)) ?_
      ((high hc ha n).monotoneOn ⟨le_rfl,ha.mono (Nat.le_succ n)⟩ ⟨k,hy.2⟩ k)
    rw [below c h.le,below c le_rfl]
    exact ih ⟨hx.1,h.le⟩ ⟨hx.1.trans h.le,le_rfl⟩ h

lemma more (c : ℝ) (a : ℕ → ℝ) (ht : 0 < t) (hn : m ≤ n) :
    mean c a m t ≤ mean c a n t := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [riesz_step]
    exact le_add_of_le_of_nonneg ih (sq_nonneg _)

end Window

end FlatContainers.Yang
end
