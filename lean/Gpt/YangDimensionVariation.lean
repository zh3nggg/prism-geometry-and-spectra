import Gpt.YangDimensionIsolated

/-!
A one-sided first variation of two consecutive entries. The direction
preserves the sum and decreases all tests after the pair.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

open Window

variable {K t : ℝ}

def exchangeSlope (c : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  c*a n - (2+c)*(a (n+1)-a n) - slopeError c a (n+1)

lemma moved_left (c : ℝ) (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    yang c (average a n t) n = yang c a n + t*(slopeError c a n + n*t) := by
  rw [← cost_eq,average_left,cost_congr (fun _ hi => average_head a t hi),
    expansion,yang_expansion,slopeError]
  ring

lemma moved_right (c : ℝ) (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    yang c (average a n t) (n+1) =
      yang c a (n+1) + t*(exchangeSlope c a n + (n+4+2*c)*t) := by
  rw [← cost_eq,average_right,cost_add,average_left,
    cost_congr (fun _ hi => average_head a t hi),expansion,yang_expansion,
    exchangeSlope,slopeError,prefixSum_succ,sum_range_succ]
  push_cast
  ring

lemma move_test {y u v : ℝ} (hy : y ≤ 0) (hh : y < 0 ∨ u < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, y + t*(u + v*t) ≤ 0 := by
  rcases hh with h|h
  · have hcont : Continuous fun t : ℝ => y + t*(u + v*t) := by fun_prop
    have hl := (hcont.tendsto 0).eventually (eventually_lt_nhds (b := 0) (by simpa using h))
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds] with t ht using le_of_lt ht
  have hcont : Continuous fun t : ℝ => u + v*t := by fun_prop
  have hl := (hcont.tendsto 0).eventually (eventually_lt_nhds (b := 0) (by simpa using h))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds,hp] with t ht ht'
  exact add_nonpos hy (mul_nonpos_of_nonneg_of_nonpos ht'.le (le_of_lt ht))

lemma Optimal.variation (hc : 0 < c) (ha : Optimal c a K) (hn : 0 < n)
    (hg : a n < a (n+1)) (h : yang c a n < 0 ∨ slopeError c a n < 0) :
    yang c a (n+1) = 0 ∧ 0 ≤ exchangeSlope c a n := by
  by_contra! hh
  have hu : yang c a (n+1) < 0 ∨ exchangeSlope c a n < 0 := by
    rcases (ha.good.inequalities (n+1)).eq_or_lt with he|hl
    · exact .inr (hh he)
    exact .inl hl
  have hl := move_test (v := (n:ℝ)) (ha.good.inequalities n) h
  have hr := move_test (v := (n:ℝ)+4+2*c) (ha.good.inequalities _) hu
  have hgap := (eventually_lt_nhds (sub_pos.mpr hg)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he,hf,hk⟩ := (hp.and (hl.and (hr.and hgap))).exists
  have hb : Raw c (average a n t) := by
    refine ⟨(average_head a t hn).trans ha.good.start,?_⟩
    intro i
    rcases lt_or_ge i n with hi | hi
    · rw [← cost_eq,average_head a t hi,
        cost_congr (fun _ hj => average_head a t (hj.trans hi))]
      exact ha.good.inequalities _
    rcases hi.eq_or_lt with rfl | hi
    · rwa [moved_left]
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · rwa [moved_right]
    rw [← cost_eq,average_after a t hi,average_cost c a hi,cost_eq]
    exact (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))).trans
      (ha.good.inequalities _)
  have hl : law c (average a n t) K := by
    apply ha.limit.congr'
    filter_upwards [eventually_ge_atTop (n+2)] with i hi
    rw [normalized,normalized,average_after a t hi]
  have he := congrFun (ha.unique hc hb hl) n
  rw [average_left] at he
  linarith only [ht,he]

end Energy

end FlatContainers.Yang
end
