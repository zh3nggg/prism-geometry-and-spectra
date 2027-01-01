import Gpt.YangDimensionClass

/-!
Finite checkpoints for the numerical Yang class. Between consecutive
levels the same polynomial is strictly negative. Truncation by a fixed
ceiling preserves all inequalities.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Window

open Energy

variable {t u z : ℝ}

def cost (c : ℝ) (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range n, (t-a i)*(t-(1+c)*a i)

def cap (a : ℕ → ℝ) (t : ℝ) (i : ℕ) := min (a i) t

lemma cost_eq (c : ℝ) (a : ℕ → ℝ) (n : ℕ) : cost c a n (a n) = yang c a n := rfl

lemma cost_add (c : ℝ) (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    cost c a (n+1) t = cost c a n t + (t-a n)*(t-(1+c)*a n) :=
  sum_range_succ _ _

lemma cost_congr (he : ∀ i < n, a i = b i) (c t : ℝ) :
    cost c a n t = cost c b n t := by
  apply sum_congr rfl
  intro i hi
  rw [he i (mem_range.mp hi)]

lemma expansion (c : ℝ) (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    cost c a n t = n*t^2 - (2+c)*prefixSum a n*t +
      (1+c)*∑ i ∈ range n, a i^2 := by
  induction n with
  | zero => simp [cost,prefixSum]
  | succ n ih =>
    rw [cost_add,ih,prefixSum_succ,sum_range_succ]
    push_cast
    ring

lemma lower (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    cost c a (n+1) (a n) = yang c a n := by
  rw [cost_add,sub_self,zero_mul,add_zero,cost_eq]

lemma interior_neg (ha : Relaxed c a) (hl : a n < t) (hu : t < a (n+1)) :
    cost c a (n+1) t < 0 := by
  have he (v w : ℝ) :
      (w-v)*cost c a (n+1) t =
        (w-t)*cost c a (n+1) v + (t-v)*cost c a (n+1) w -
          ((n+1:ℕ):ℝ)*(w-v)*(w-t)*(t-v) := by
    simp only [expansion]
    ring
  have h₀ : a n < a (n+1) := hl.trans hu
  refine neg_of_mul_neg_right ?_ (sub_nonneg.mpr h₀.le)
  rw [he,lower,cost_eq]
  have hw := sub_pos.mpr hu
  have hv := sub_pos.mpr hl
  have hf := sub_pos.mpr h₀
  exact sub_neg.mpr ((add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw.le (ha.inequalities n))
    (mul_nonpos_of_nonneg_of_nonpos hv.le (ha.inequalities (n+1)))).trans_lt (by positivity))

lemma between (ha : Relaxed c a) (hl : a n ≤ t) (hu : t ≤ a (n+1)) :
    cost c a (n+1) t ≤ 0 := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [lower]
    exact ha.inequalities _
  rcases hu.eq_or_lt with rfl | hu
  · exact ha.inequalities _
  exact (interior_neg ha hl hu).le

lemma at_cap (ha : Relaxed c a) (hn : t ≤ a n) :
    cost c (cap a t) n t ≤ 0 := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rcases le_total t (a n) with hu | hl
    · rw [cost_add,show cap a t n = t from min_eq_right hu,sub_self,zero_mul,add_zero]
      exact ih hu
    have hh (i : ℕ) (hi : i < n+1) : cap a t i = a i :=
      min_eq_left ((ha.mono (Nat.le_of_lt_succ hi)).trans hl)
    rw [cost_congr hh]
    exact between ha hl hn

lemma cap_ok (ha : Relaxed c a) (ht : 1 ≤ t) :
    Relaxed c (cap a t) := by
  refine ⟨by simp [cap,ha.start,min_eq_left ht],fun _ _ hij => min_le_min (ha.mono hij) le_rfl,?_⟩
  intro n
  rw [← cost_eq]
  rcases le_total t (a n) with hn | hn
  · rw [show cap a t n = t from min_eq_right hn]
    exact at_cap ha hn
  have hh (i : ℕ) (hi : i < n) : cap a t i = a i :=
    min_eq_left ((ha.mono hi.le).trans hn)
  rw [cost_congr hh,show cap a t n = a n from min_eq_left hn]
  exact ha.inequalities _

end Window

end FlatContainers.Yang
end
