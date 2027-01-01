import Gpt.YangDimensionSteep
import Gpt.YangDimensionSymmetric
import Gpt.YangDimensionQuadratic

/-!
The quadratic rate requires the discriminant estimate only on the
single infinite maximizer, never on a finite numerical witness.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {N : ℕ} {u K s : ℝ}

lemma power_square (c : ℝ) (hn : 0 < n) :
    (power c n)^2 = (n:ℝ)^(2+c) := by
  rw [power,sq,← Real.rpow_add (by positivity),show 1+c/2+(1+c/2) = 2+c by ring]

def penalty (n : ℕ) := 1 - 1/(4*(n:ℝ)^2)

lemma penalty_pos (hn : 0 < n) : 0 < penalty n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [penalty,sub_pos,div_lt_iff₀ (by positivity)]
  nlinarith only [hh]

lemma penalty_eq (hn : 0 < n) :
    (n:ℝ)*n*penalty n = ((n:ℝ)-1/2)*(n+1/2) := by
  rw [penalty]
  field_simp
  ring

lemma cutoff (hu : c ≤ 1) (hn : 0 < n) :
    power c n ^ 2 * penalty n ≤ normalizer c n := by
  let r := (1+c)/2
  have hp := penalty_pos hn
  have hm := sub_pos.mpr (half_lt hn)
  have he : normalizer c n = power c n ^ 2 * (penalty n)^r := by
    rw [normalizer,mul_assoc,← Real.mul_rpow hm.le (by positivity),← penalty_eq hn,
      Real.mul_rpow (by positivity) hp.le,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_add (by positivity),← mul_assoc, power_square c hn]
    rw [show 2+c = (1+c)/2+(1+c)/2+1 by ring,Real.rpow_add_one (by positivity),
      mul_comm (n:ℝ)]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Real.self_le_rpow_of_le_one hp.le (by rw [penalty]; exact sub_le_self _ (by positivity))
    (by unfold r; linarith)

lemma spread_upper (hc : 0 < c) (hu : c ≤ 1) (ha : Best c a K) (hn : 0 < n) :
    4*(n:ℝ)^2*spread c a n ≤ 3*c*(2+c)*prefixSum a n ^ 2 := by
  cases n with
  | zero => omega
  | succ k =>
    have hh := (ha.structure_bound hc k).2.2
    have hl : 2*↑(k+1:ℕ)*(c*a k) ≤ c*(2+c)*prefixSum a (k+1) := by
      have hk := (ha.bound hc k).1
      unfold slopeError at hk
      rw [prefixSum_succ]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hk.le hc.le]
    have hv : c*(2+c) ≤ 3 := by nlinarith only [hc,hu]
    have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*(↑(k+1:ℕ):ℝ)^2 by positivity)
    have h₂ := pow_le_pow_left₀ (by have := ha.good.pos k; positivity) hl 2
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hv
      (show 0 ≤ c*(2+c)*prefixSum a (k+1)^2 by positivity)]

def extra (n : ℕ) := 1 + 1/(n:ℝ)^2

lemma extra_penalty (hn : 0 < n) :
    4*(n:ℝ)^2+3 ≤ 4*(n:ℝ)^2*(extra n)^2*penalty n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have h₂ : (1:ℝ) ≤ (n:ℝ)^4 := by nlinarith only [h₁]
  rw [extra,penalty]
  field_simp
  linarith only [h₁,h₂]

lemma bound_from_above (hc : 0 < c) (hu : c ≤ 1) (ha : Best c a K) (hn : 0 < n) :
    2*(1+c)*energy c a n ≤ (extra n)^2 * penalty n * c*(2+c)*prefixSum a n ^ 2 := by
  have hh := spread_upper hc hu ha hn
  unfold spread at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*(n:ℝ)^2 by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right (extra_penalty hn)
    (show 0 ≤ c*(2+c)*prefixSum a n ^ 2 by positivity)]

theorem fast_upper (hc : 0 < c) (hu : c ≤ 1) (ha : Best c a K) (hn : 0 < n) :
    K ≤ guess c n (prefixSum a n)*extra n := by
  have hp := power_pos hn c
  have hx := penalty_pos hn
  have hl := prefix_pos ha.good.pos hn
  have he := sharp_prefix hc hu (relax ha.good) ha.limit hn
  rw [div_le_div_iff₀ (by positivity) (normalizer_pos hn c)] at he
  have h₀ := (mul_le_mul_of_nonneg_left (cutoff hu hn)
    (show 0 ≤ 2*c*K^2 by positivity)).trans he
  have h₁ : 4*K^2*power c n^2 ≤
      (2+c)^2*prefixSum a n ^ 2*(extra n)^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hc hx)
    linarith only [h₀,mul_le_mul_of_nonneg_right (bound_from_above hc hu ha hn)
      (show 0 ≤ 2+c by positivity)]
  have he' : 0 < extra n := by unfold extra; positivity
  rw [guess]
  apply le_of_sq_le_sq _ (by positivity)
  field_simp
  linarith only [h₁]

end Certificate

end FlatContainers.Yang
end
