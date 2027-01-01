import Gpt.YangDimensionPremium

/-!
Coordinatewise stability for any asymptotically optimal array of
prefixes. Entries beyond the inspected coordinate are immaterial.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Window

open Energy

variable {K L d : ℝ} {F : ℕ → ℕ → ℝ}

def pack (c z : ℝ) := (ratio c)^2 / (share c*z) ^ (2/c)

lemma pack_point (hc : 0 < c) (hf : ∀ i, Relaxed c (F i)) (hn : 0 < n) :
    pack c (normalized c (diagonal F) n) = charges c F n := by
  have hh := (hf n).pos n
  have hs := share_pos hc
  rw [pack,normalized,diagonal,charges,point,threshold,← mul_div_assoc,
    Real.div_rpow (by positivity) (by positivity),power_cancel hc hn]
  field_simp

lemma pack_unpack (hc : 0 < c) (hd : 0 < d) : pack c (unpack c d) = d := by
  have hs := share_pos hc
  have hr := ratio_pos hc
  rw [pack,unpack,mul_div_cancel₀ _ hs.ne',← Real.rpow_mul (by positivity),
    show (c/2)*(2/c) = 1 by field_simp,Real.rpow_one]
  field_simp

lemma scale_grows (hc : 0 < c) (hL : 0 < L) (hl : law c (diagonal F) L) :
    Tendsto (heights c F) atTop atTop := by
  refine Tendsto.const_mul_atTop (share_pos hc) (f := diagonal F) ?_
  have hb : Tendsto (fun n : ℕ => L/2*(n:ℝ)^(c/2)) atTop atTop :=
    ((tendsto_rpow_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (half_pos hL)
  apply tendsto_atTop_mono' atTop _ hb
  unfold law normalized at hl
  filter_upwards [hl.eventually (eventually_gt_nhds (half_lt_self hL)),
    eventually_gt_atTop 0] with n hn hn'
  exact ((lt_div_iff₀ (by positivity)).mp hn).le

lemma charged (hc : 0 < c) (hf : ∀ i, Relaxed c (F i)) (hL : 0 < L)
    (hl : law c (diagonal F) L) :
    Tendsto (charges c F) atTop (𝓝 (pack c L)) := by
  have hh := mul_pos (share_pos hc) hL
  unfold law at hl
  have he := (hl.const_mul (share c)).rpow_const (p := 2/c) (Or.inl hh.ne')
  apply (tendsto_const_nhds.div he (Real.rpow_pos_of_pos hh _).ne').congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact pack_point hc hf hn

/-- The diagonal may come from different, non-maximizing spectra
at every coordinate. Asymptotic optimality already forces the full
array to converge in the product topology. -/
theorem stable (hc : 0 < c) (ha : Best c a K) (hf : ∀ i, Relaxed c (F i))
    (hl : law c (diagonal F) (premium c*K)) :
    Tendsto F atTop (𝓝 a) := by
  have hp := mul_pos (zero_lt_one.trans (premium_gt_one hc)) ha.positive
  have hh := charged hc hf hp hl
  rw [← unpack_price hc ha.positive,pack_unpack hc (price_pos hc ha.positive)] at hh
  exact approach hc ha hf (scale_grows hc hp hl) hh

#print axioms stable

end Window

end FlatContainers.Yang
end
