import Gpt.YangDimensionPotential
import Gpt.YangDimensionParity

/-! Exact direction of a single-step relaxation in the upper-root branch. -/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Weight

variable (w : Weight c)

lemma reverse_price (hc : 0 < c) (hn : 0 < n) (hu : 2+c ≤ deficit c n) :
    w.price n < w.price (n+1) := by
  rw [deficit,le_div_iff₀ (gap_pos hc _),tilt] at hu
  have hh : gap c (n+1) < gap c n := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n+1 by positivity)
    linarith only [hu,gap_pos hc n,mul_pos hc (gap_pos hc n)]
  have he : (n+3+c)*gap c (n+1) < n*gap c n := by
    linarith only [hu,mul_lt_mul_of_pos_left hh (show 0 < 2+c by positivity)]
  have hb : n*w.p n < (n+3+c)*w.p (n+1) := by
    have h := w.p_relation n
    have hg := w.drop (n+1)
    rw [w.q_eq hn] at h
    rw [w.q_eq (Nat.succ_pos n)] at hg
    push_cast at hg
    linarith only [h,hg]
  rw [price,price,div_lt_div_iff₀ (gap_pos hc _) (gap_pos hc _)]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) n)
  linarith only [mul_lt_mul_of_pos_right hb (gap_pos hc (n+1)),
    mul_lt_mul_of_pos_left he (w.p_pos (Nat.succ_pos n))]

theorem parity (hc : 0 < c) (hu : c < 1) :
    (∀ k : ℕ, 0 < k → w.price (2*k+1) < w.price (2*k)) ∧
    ∀ᶠ k : ℕ in atTop, w.price (2*k+1) < w.price (2*k+2) := by
  constructor
  · intro k hk
    exact w.drop_price hc (by omega) (tilt_alternates hc hu k).1.le
  filter_upwards [(odd_diverges hc hu).eventually (eventually_ge_atTop (2+c))]
    with k hk using w.reverse_price hc (Nat.succ_pos _) hk

lemma reversal_condition (hc : 0 < c)
    (hu : w.price n < w.price (n+1)) :
    w.p n / w.p (n+1) < gap c n / gap c (n+1) := by
  rw [price,price,div_lt_div_iff₀ (gap_pos hc _) (gap_pos hc _)] at hu
  rw [div_lt_div_iff₀ (w.p_pos (Nat.succ_pos n)) (gap_pos hc _)]
  linarith only [hu]

end Weight

end FlatContainers.Yang
end
