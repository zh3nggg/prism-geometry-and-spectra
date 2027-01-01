import Gpt.YangDimensionClass
import Mathlib.Algebra.Order.Chebyshev

/-!
Enlarge the compact optimization domain to all normalized sequences.
Positivity follows from the inequalities. No ordering is imposed here.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

structure Raw (c : ℝ) (a : ℕ → ℝ) : Prop where
  start : a 0 = 1
  inequalities : ∀ i, yang c a i ≤ 0

def rawDomain (c : ℝ) := {a | Raw c a}

lemma Relaxed.raw (ha : Relaxed c a) : Raw c a := ⟨ha.start,ha.inequalities⟩

lemma square_mean (a : ℕ → ℝ) (n : ℕ) :
    prefixSum a n ^ 2 ≤ n * ∑ i ∈ range n, (a i)^2 := by
  simpa only [prefixSum,card_range] using
    (sq_sum_le_card_mul_sum_sq (s := range n) (f := a))

lemma Raw.mean_bounds (ha : Raw c a) (hc : 0 < c) (hp : 0 ≤ prefixSum a n) :
    prefixSum a n ≤ n*a n ∧ n*a n ≤ (1+c)*prefixSum a n := by
  have hh : (n*a n-prefixSum a n)*(n*a n-(1+c)*prefixSum a n) ≤ 0 := by
    have hu := ha.inequalities n
    rw [yang_expansion] at hu
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) hu,
      mul_le_mul_of_nonneg_left (square_mean a n) (show 0 ≤ 1+c by positivity)]
  have he : prefixSum a n ≤ (1+c)*prefixSum a n := by linarith only [mul_nonneg hc.le hp]
  constructor
  · by_contra! h
    exact (mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans_le he))).not_ge hh
  by_contra! h
  exact (mul_pos (sub_pos.mpr (he.trans_lt h)) (sub_pos.mpr h)).not_ge hh

lemma Raw.floor (ha : Raw c a) (hc : 0 < c) (n : ℕ) : 1 ≤ a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ha.start.ge
    have hh : (n:ℝ) ≤ prefixSum a n := by
      simpa only [prefixSum,sum_const,card_range,nsmul_eq_mul,mul_one] using
        (sum_le_sum (s := range n) (f := fun _ => (1:ℝ)) (g := a)
          fun i hi => ih i (mem_range.mp hi))
    have ht := hh.trans (ha.mean_bounds hc ((Nat.cast_nonneg n).trans hh)).1
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    rwa [mul_one]

lemma Raw.pos (ha : Raw c a) (hc : 0 < c) (n : ℕ) : 0 < a n :=
  zero_lt_one.trans_le (ha.floor hc n)

lemma Raw.feasible (ha : Raw c a) (hc : 0 < c) : Feasible c a :=
  ⟨ha.pos hc,ha.inequalities⟩

lemma Raw.bounds (ha : Raw c a) (hc : 0 < c) (n : ℕ) :
    prefixSum a n ≤ n*a n ∧ n*a n ≤ (1+c)*prefixSum a n :=
  ha.mean_bounds hc (sum_nonneg fun i _ => (ha.pos hc i).le)

lemma Raw.majorant (ha : Raw c a) (hc : 0 < c) (n : ℕ) :
    prefixSum a (n+1) ≤ (2+c)^n := by
  induction n with
  | zero => simp [prefixSum,ha.start]
  | succ n ih =>
    have hu := (ha.bounds hc (n+1)).2
    have hh := ha.pos hc (n+1)
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le
    push_cast at hu
    rw [prefixSum_succ,pow_succ]
    linarith only [hu,he,mul_le_mul_of_nonneg_right ih
      (show 0 ≤ 2+c by positivity)]

lemma raw_closed (c : ℝ) : IsClosed (rawDomain c) := by
  let S := {a : ℕ → ℝ | a 0 = 1}
  let T := {a : ℕ → ℝ | ∀ i, yang c a i ≤ 0}
  have eq : rawDomain c = S ∩ T := by
    ext a
    exact ⟨fun h => ⟨h.start,h.inequalities⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [eq]
  refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) ?_
  unfold T
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_yang c i) continuous_const

theorem raw_compact (hc : 0 < c) : IsCompact (rawDomain c) := by
  have hs : rawDomain c ⊆ Set.Icc (0 : ℕ → ℝ) (fun n => (2+c)^n) := by
    intro a ha
    change Raw c a at ha
    refine ⟨fun i => (ha.pos hc i).le,fun i => le_trans ?_ (ha.majorant hc i)⟩
    rw [prefixSum_succ]
    exact le_add_of_nonneg_left (sum_nonneg fun j _ => (ha.pos hc j).le)
  exact isCompact_Icc.of_isClosed_subset (raw_closed c) hs

lemma raw_bound (hc : 0 < c) (ha : Raw c a) (hn : shift c < n)
    (ht : Tendsto (normEnergy c a) atTop (𝓝 x)) : x ≤ normEnergy c a n :=
  le_of_tendsto ht (eventually_atTop.2 ⟨n,fun _ => (ha.feasible hc).order hc hn⟩)

end Energy

end FlatContainers.Yang
end
