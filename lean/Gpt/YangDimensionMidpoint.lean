import Gpt.YangDimensionExtremal

/-! Convexity, with a uniform strict margin past a differing coordinate. -/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

def mid (a b : ℕ → ℝ) (i : ℕ) := (a i + b i)/2

lemma mid_law {K : ℝ} (ha : law c a K) (hb : law c b K) : law c (mid a b) K := by
  unfold law normalized at ha hb ⊢
  have hh := (ha.add hb).div_const 2
  rw [show (K+K)/2=K by ring] at hh
  exact hh.congr' (Eventually.of_forall fun i => by unfold mid; ring)

lemma polarize (c : ℝ) (a b : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    4*x*yang c (mid a b) n + yang c (fun i => a i-x*b i) n =
      (1+x)*yang c a n + x*(1+x)*yang c b n := by
  unfold yang
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold mid; ring

lemma centered_mid (hc : 0 < c) (ha : Raw c a) (hb : Raw c b)
    (hx : 0 < x) (h : x*prefixSum b n = prefixSum a n) :
    4*x*yang c (mid a b) n + (∑ i ∈ range n, (a i-x*b i)^2) ≤ 0 := by
  have he := polarize c a b x n
  have hz : prefixSum (fun i => a i - x*b i) n = 0 := by
    simpa only [prefixSum,sum_sub_distrib,← mul_sum,sub_eq_zero] using h.symm
  rw [yang_expansion c (fun i => a i-x*b i),hz] at he
  have hs : 0 ≤ ∑ i ∈ range n, (a i-x*b i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [he,mul_nonneg hc.le hs,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (a n-x*b n)),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+x by positivity) (ha.inequalities n),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x*(1+x) by positivity) (hb.inequalities n)]

theorem mid_raw (hc : 0 < c) (ha : Raw c a) (hb : Raw c b) :
    Raw c (mid a b) := by
  constructor
  · rw [mid,ha.start,hb.start]
    norm_num

  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have hp := prefix_pos (hb.pos hc) hn
  have hx := div_pos (prefix_pos (ha.pos hc) hn) hp
  have hh := centered_mid hc ha hb hx (div_mul_cancel₀ _ hp.ne')
  apply nonpos_of_mul_nonpos_right _ (mul_pos (by norm_num : (0:ℝ) < 4) hx)
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans hh

lemma distance (u v x : ℝ) :
    2*x*(u-v)^2 ≤ (2+u^2+v^2)*((1-x)^2+(u-x*v)^2) := by
  linarith only [sq_nonneg ((1-x)+u*(u-x*v)),sq_nonneg ((1-x)+v*(u-x*v)),
    sq_nonneg ((1-x)*(u-v))]

lemma strict_raw (hc : 0 < c) (ha : Raw c a) (hb : Raw c b)
    {k : ℕ} (hk : a k ≠ b k) :
    ∃ η : ℝ, 0 < η ∧ ∀ n ≥ k+1, yang c (mid a b) n ≤ -η := by
  let D := 2+(a k)^2+(b k)^2
  have hd : 0 < D := by unfold D; positivity
  have hk' : (0:ℕ) ≠ k := by
    rintro rfl
    exact hk (ha.start.trans hb.start.symm)
  refine ⟨(a k-b k)^2/(2*D),div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
    (by positivity),?_⟩
  intro n hn
  have hn' : 0 < n := by omega
  let x := prefixSum a n / prefixSum b n
  have hx : 0 < x := div_pos (prefix_pos (ha.pos hc) hn') (prefix_pos (hb.pos hc) hn')
  have hh := centered_mid hc ha hb hx (div_mul_cancel₀ _ (prefix_pos (hb.pos hc) hn').ne')
  have hs : (1-x)^2+(a k-x*b k)^2 ≤ ∑ i ∈ range n, (a i-x*b i)^2 := by
    have hu : ({0,k} : Finset ℕ) ⊆ range n := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      exact mem_range.mpr (by omega)
    have ht := sum_le_sum_of_subset_of_nonneg (f := fun i => (a i-x*b i)^2)
      hu (fun _ _ _ => sq_nonneg _)
    simpa [hk',ha.start,hb.start] using ht
  have h₁ : 2*x*(a k-b k)^2 ≤ D*∑ i ∈ range n, (a i-x*b i)^2 :=
    (distance _ _ _).trans (mul_le_mul_of_nonneg_left hs hd.le)
  rw [← neg_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*x by positivity)
  linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos hd.le hh]


theorem mid_relaxed (hc : 0 < c) (ha : Relaxed c a) (hb : Relaxed c b) :
    Relaxed c (mid a b) := by
  have hh := mid_raw hc ha.raw hb.raw
  exact ⟨hh.start,fun _ _ hij => div_le_div_of_nonneg_right
    (add_le_add (ha.mono hij) (hb.mono hij)) (by norm_num),hh.inequalities⟩

lemma strict_mid (hc : 0 < c) (ha : Relaxed c a) (hb : Relaxed c b)
    {k : ℕ} (hk : a k ≠ b k) :
    ∃ η : ℝ, 0 < η ∧ ∀ n ≥ k+1, yang c (mid a b) n ≤ -η :=
  strict_raw hc ha.raw hb.raw hk

end Energy

end FlatContainers.Yang
end
