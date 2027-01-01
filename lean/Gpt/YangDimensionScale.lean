import Gpt.YangDimensionEnergy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A shifted power weight absorbs the error of order (1/n)^2.
The terms involving the discriminant are retained. -/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

def scale (c : ℝ) (n : ℕ) := ((n:ℝ)-shift c) ^ (2+c)
def normEnergy (c : ℝ) (a : ℕ → ℝ) (n : ℕ) := energy c a n / scale c n
def defect (c : ℝ) (a : ℕ → ℝ) (n : ℕ) := spread c a n / scale c (n+1)

lemma shift_pos (hc : 0 < c) : 0 < shift c := by unfold shift; positivity
lemma cost_pos (hc : 0 < c) : 0 < cost c := mul_pos (shift_pos hc) (by positivity)
lemma scale_pos (hn : shift c < n) : 0 < scale c n :=
  Real.rpow_pos_of_pos (sub_pos.mpr hn) _

lemma later (hn : shift c < n) : shift c < (↑(n+1 : ℕ) : ℝ) := by
  rw [Nat.cast_succ]; linarith only [hn]

lemma advance (hc : 0 < c) (hn : shift c < n) :
    (1+(2+c)/n+cost c/(n:ℝ)^2)*scale c n ≤ scale c (n+1) := by
  have hp := sub_pos.mpr hn
  have h₀ := shift_pos hc
  have ht := h₀.trans hn
  have hk : 1+(2+c)/n+cost c/(n:ℝ)^2 ≤ 1 + (2+c)*(1/(n-shift c)) := by
    rw [cost]
    field_simp
    linarith only [mul_nonneg (show (0:ℝ) ≤ 2+c by positivity) (sq_nonneg (shift c))]
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ (1:ℝ)/(n-shift c) by linarith only [one_div_pos.mpr hp])
    (show 1 ≤ 2+c by linarith)
  apply (mul_le_mul_of_nonneg_right (hk.trans hb) (scale_pos hn).le).trans
  unfold scale
  rw [← Real.mul_rpow (by positivity) hp.le,Nat.cast_succ]
  apply le_of_eq
  congr 1
  field_simp
  ring

lemma scale_grows (hc : 0 < c) (hn : shift c < n) :
    scale c n ≤ scale c (n+1) := by
  unfold scale
  rw [Nat.cast_succ]
  apply Real.rpow_le_rpow (sub_nonneg.mpr hn.le) _ (by positivity)
  linarith

namespace Feasible

variable (ha : Feasible c a)
include ha

lemma norm_nonneg (hc : 0 < c) (hn : shift c < n) : 0 ≤ normEnergy c a n :=
  div_nonneg (ha.bound_energy hc n) (scale_pos hn).le

lemma defect_nonneg (hn : shift c < n) : 0 ≤ defect c a n :=
  div_nonneg (ha.spread_nonnegative n) (scale_pos (later hn)).le

lemma descent (hc : 0 < c) (hn : shift c < n) :
    normEnergy c a (n+1) + defect c a n/(2*n) ≤ normEnergy c a n := by
  have hp := (shift_pos hc).trans hn
  have h₀ : 0 < n := by exact_mod_cast hp
  unfold normEnergy defect
  rw [div_right_comm (spread _ _ _),← add_div,
      div_le_div_iff₀ (scale_pos (later hn)) (scale_pos hn)]
  apply (mul_le_mul_of_nonneg_right (ha.recurrence hc h₀) (scale_pos hn).le).trans
  rw [mul_comm _ (energy _ _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (advance hc hn) (ha.bound_energy hc n)

lemma nonincrease (hc : 0 < c) (hn : shift c < n) :
    normEnergy c a (n+1) ≤ normEnergy c a n :=
  le_trans (le_add_of_nonneg_right (div_nonneg (ha.defect_nonneg hn) (by positivity)))
    (ha.descent hc hn)

lemma order (hc : 0 < c) (hm : shift c < m) (hmn : m ≤ n) :
    normEnergy c a n ≤ normEnergy c a m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact (ha.nonincrease hc (hm.trans_le (by exact_mod_cast hn))).trans ih

lemma speed (hc : 0 < c) (hn : shift c < n) :
    (energy c a (n+1)-energy c a n)/scale c (n+1) ≤
      ((2+c)+cost c) * normEnergy c a n / n := by
  have hp := (shift_pos hc).trans hn
  have h₀ : 0 < n := by exact_mod_cast hp
  have hr : 1 ≤ (n:ℝ) := by exact_mod_cast h₀
  have hv := ha.recurrence hc h₀
  have hg := ha.bound_energy hc n
  have ht := cost_pos hc
  have hi : cost c * energy c a n / (n:ℝ)^2 ≤ cost c * energy c a n / n :=
    div_le_div_of_nonneg_left (by positivity) hp (by nlinarith only [hr])
  have hb : energy c a (n+1)-energy c a n ≤ ((2+c)+cost c)*energy c a n / n := by
    have hh := le_trans
      (le_add_of_nonneg_right (div_nonneg (ha.spread_nonnegative n)
        (show (0:ℝ) ≤ 2*n by positivity))) hv
    rw [add_mul,add_mul,one_mul,div_mul_eq_mul_div,div_mul_eq_mul_div] at hh
    rw [add_mul,add_div]
    linarith only [hh,hi]
  unfold normEnergy
  rw [← mul_div_assoc,div_right_comm _ (scale c n)]
  exact (div_le_div_of_nonneg_right hb (scale_pos (later hn)).le).trans
    (div_le_div_of_nonneg_left (by positivity) (scale_pos hn) (scale_grows hc hn))

lemma increments (hc : 0 < c) (hn : shift c < n) :
    defect c a (n+1) ≤ defect c a n +
      (2*(1+c)*((2+c)+cost c))*normEnergy c a n / n := by
  have hh : spread c a (n+1)-spread c a n ≤
      2*(1+c)*(energy c a (n+1)-energy c a n) := by
    have hz : prefixSum a n ≤ prefixSum a (n+1) := by
      rw [prefixSum_succ]
      exact le_add_of_nonneg_right (ha.pos n).le
    have ht := sum_nonneg (s := range n) fun i _ => (ha.pos i).le
    have he := pow_le_pow_left₀ (show 0 ≤ prefixSum a n from ht) hz 2
    unfold spread
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ c*(2+c) by positivity)]
  unfold defect
  apply (div_le_div_of_nonneg_left (ha.spread_nonnegative (n+1)) (scale_pos (later hn))
    (scale_grows hc (later hn))).trans
  rw [← sub_le_iff_le_add',← sub_div]
  apply (div_le_div_of_nonneg_right hh (scale_pos (later hn)).le).trans
  rw [mul_div_assoc,mul_assoc (2*(1+c)),mul_div_assoc (2*(1+c))]
  exact mul_le_mul_of_nonneg_left (ha.speed hc hn) (by positivity)

end Feasible
end Energy

end FlatContainers.Yang
end
