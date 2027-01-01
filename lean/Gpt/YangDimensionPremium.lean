import Gpt.YangDimensionFamily

/-!
The explicit premium for optimizing each coordinate separately.
Notation: c = 4/d and the common growth exponent is c/2 = 2/d.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Window

open Energy

variable {K t d z : ℝ} {F : ℕ → ℕ → ℝ}

def premium (c : ℝ) := 2*((1+c)/(2+c)) ^ (1+c/2)

def unpack (c d : ℝ) := (ratio c ^ 2/d) ^ (c/2) / share c

def diagonal (F : ℕ → ℕ → ℝ) (i : ℕ) := F i i

theorem premium_gt_one (hc : 0 < c) : 1 < premium c := by
  have hn := one_add_mul_self_lt_rpow_one_add
    (show (-1:ℝ) ≤ -(1/(2+c)) by
      rw [neg_le_neg_iff,div_le_one (by positivity)]
      linarith)
    (neg_ne_zero.mpr (by positivity)) (show (1:ℝ) < 1+c/2 by linarith)
  rw [show 1 + -(1/(2+c)) = (1+c)/(2+c) by field_simp; ring] at hn
  have hh : 1+(1+c/2)* -(1/(2+c)) = (1:ℝ)/2 := by
    field_simp
    ring
  unfold premium
  linarith only [hn,hh]

lemma price_pos (hc : 0 < c) (hK : 0 < K) : 0 < price c K :=
  div_pos (factor_pos hc) (by positivity)

lemma unpack_point (hc : 0 < c) (hz : 0 < z) (hn : 0 < n) :
    unpack c (point c n z) = z/(n:ℝ)^(c/2) := by
  have hh : 0 < threshold c z := mul_pos (share_pos hc) hz
  have he : ratio c ^ 2 / point c n z = threshold c z ^ (2/c) / n := by
    have hu := ratio_pos hc
    unfold point
    field_simp
  rw [unpack,he,Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hh.le,
    show (2/c)*(c/2) = 1 by field_simp, Real.rpow_one,threshold]
  have hs := share_pos hc
  field_simp

lemma unpack_price (hc : 0 < c) (hK : 0 < K) :
    unpack c (price c K) = premium c*K := by
  have he : ratio c ^ 2 / price c K = (1+c)/(2+c)*K^(2/c) := by
    rw [price,factor,ratio]
    field_simp
  rw [unpack,he,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hK.le,
    show (2/c)*(c/2) = 1 by field_simp, Real.rpow_one,share,premium,
    Real.rpow_add (by positivity),Real.rpow_one]
  field_simp

lemma unpack_anti (hc : 0 < c) (hd : 0 < d) (he : d < t) :
    unpack c t < unpack c d := by
  have ht := hd.trans he
  refine div_lt_div_of_pos_right (Real.rpow_lt_rpow ?_ ?_ (half_pos hc)) (share_pos hc)
  · exact div_nonneg (sq_nonneg _) ht.le
  exact div_lt_div_of_pos_left (sq_pos_of_pos (ratio_pos hc)) hd he

lemma diagonal_strict (hc : 0 < c) (hf : ∀ i, Peak c i (F i)) (hm : 0 < m) (hi : m < n) :
    normalized c (diagonal F) n < normalized c (diagonal F) m := by
  have he := unpack_anti hc (charges_pos hc (fun i => (hf i).good) hm)
    (charges_strict hc hf hi)
  unfold charges at he
  rwa [unpack_point hc ((hf n).good.pos n) (hm.trans hi),
    unpack_point hc ((hf m).good.pos m) hm] at he

theorem diagonal_limit (hc : 0 < c) (ha : Best c a K) (hf : ∀ i, Peak c i (F i)) :
    law c (diagonal F) (premium c*K) := by
  have hh := charges_limit hc ha hf
  have hp := price_pos hc ha.positive
  have hd := ((tendsto_const_nhds (x := (ratio c)^2)).div hh hp.ne').rpow_const
    (p := c/2) (Or.inr (half_pos hc).le)
  rw [← unpack_price hc ha.positive]
  apply (hd.div_const (share c)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact unpack_point hc ((hf n).good.pos n) hn

theorem strict_lower (hc : 0 < c) (ha : Best c a K) (hf : ∀ i, Peak c i (F i))
    (hn : 0 < n) :
    premium c*K < normalized c (diagonal F) n := by
  refine lt_of_le_of_lt ?_ (diagonal_strict hc hf hn (Nat.lt_succ_self n))
  apply le_of_tendsto (diagonal_limit hc ha hf)
  filter_upwards [eventually_gt_atTop (n+1)] with i hi
  exact (diagonal_strict hc hf (Nat.succ_pos n) hi).le

#print axioms premium_gt_one
#print axioms diagonal_limit
#print axioms diagonal_strict
#print axioms prefixes_tendsto
#print axioms Peak.unique

end Window

end FlatContainers.Yang
end
