import Gpt.YangDimensionDual
import Gpt.YangDimensionArrays

/-!
Dimension five, 400 terms. The finite sum is bounded by an integer
primal and dual pair. The sharper upper bound on the infinite limit
uses the second dual sequence, for the energy.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Arithmetic
namespace Five

open Energy Certificate

variable {K u : ℝ}

lemma scale_positive : 0 < scale := by decide

lemma exists_prefix : ∃ b, Relaxed (4/5) b ∧ total/(scale:ℝ) ≤ prefixSum b 400 := by
  have hh : 1 + entries.length = 400 := by decide +kernel
  have hp := primal_sound (by decide : 0 < 5) scale_positive entries_ok
  rw [hh] at hp
  simp only [Nat.cast_ofNat] at hp
  exact hp

lemma total_bound (ha : Relaxed (4/5) a) :
    prefixSum a 400 ^ 2 ≤ maxTotalSq / (5*(scale:ℝ)) := by
  have he := upper_sum (by decide : 0 < 5) scale_positive (a := a)
    (by norm_num; exact ha) upper_ok
  simp only [Nat.cast_ofNat,Nat.reduceAdd] at he
  exact he

lemma energy_bound (ha : Relaxed (4/5) a) :
    energy (4/5) a 400 ≤ maxEnergy / (5*(scale:ℝ)) := by
  have he := upper_energy (by decide : 0 < 5) scale_positive (a := a) (i := 399)
    (by norm_num; exact ha) energy_ok
  norm_num at he
  exact he

set_option maxRecDepth 4096 in
lemma sum_bounds (hb : Leader (4/5) 400 b) :
    4667.832780505 < prefixSum b 400 ∧ prefixSum b 400 < 4667.832780599 := by
  obtain ⟨a,ha,hh⟩ := exists_prefix
  have he := hb.maximum a ha
  rw [readout,readout,div_le_div_iff_of_pos_right (by positivity)] at he
  constructor
  · have hl : (4667.832780505:ℝ) < total/(scale:ℝ) := by norm_num [total,scale]
    exact hl.trans_le (hh.trans he)
  have hu : maxTotalSq / (5*(scale:ℝ)) < (4667.832780599:ℝ)^2 := by
    norm_num [maxTotalSq,scale]
  by_contra! h
  exact hu.not_ge (le_trans (pow_le_pow_left₀ (by norm_num) h 2) (total_bound hb.good))

lemma decimal_lower :
    1.48716097 < guess (4/5) 400 (total/(scale:ℝ))/buffer 400 := by
  have he : power (4/5) 400 ^ 5 = (400:ℝ)^7 := by
    rw [power,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hp := power_pos (by decide : 0 < 400) (4/5)
  rw [lt_div_iff₀ (buffer_pos _),guess,← mul_div_assoc,lt_div_iff₀ hp]
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num [scale,total]) h 5
  rw [mul_pow _ (power _ _),he] at hh
  norm_num [scale,total,buffer] at hh

lemma decimal_upper :
    maxEnergy / (5*(scale:ℝ)) <
      (2*(4/5)*1.48716668^2/((1+4/5)*(2+4/5))) * normalizer (4/5) 400 := by
  have he : normalizer (4/5) 400 ^ 10 =
      (400:ℝ)^10 * (400-1/2)^9 * (400+1/2)^9 := by
    rw [normalizer,mul_pow,mul_pow,← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  by_contra! h
  have hp := normalizer_pos (by decide : 0 < 400) (4/5)
  have hh := pow_le_pow_left₀ (by positivity) h 10
  rw [mul_pow _ (normalizer _ _),he] at hh
  norm_num [maxEnergy,scale] at hh

theorem limit_bounds (ha : Best (4/5) a K) : 1.48716097 < K ∧ K < 1.48716668 := by
  obtain ⟨b,hb,hh⟩ := exists_prefix
  have hc : (0:ℝ) < 4/5 := by norm_num
  have hu : (4:ℝ)/5 ≤ 1 := by norm_num
  have hn : 0 < 400 := by decide
  constructor
  · have hp := power_pos hn (4/5)
    have hq := buffer_pos 400
    refine decimal_lower.trans_le (le_trans ?_ (fast_lower hc hu ha hb hn))
    unfold guess
    gcongr
  have he := sharp_prefix hc hu (relax ha.good) ha.limit hn
  have hp := normalizer_pos hn (4/5)
  rw [le_div_iff₀ hp] at he
  have hh := (he.trans (energy_bound (relax ha.good))).trans_lt decimal_upper
  by_contra! h
  exact hh.not_ge (by gcongr)

end Five
end Arithmetic

end FlatContainers.Yang
end
