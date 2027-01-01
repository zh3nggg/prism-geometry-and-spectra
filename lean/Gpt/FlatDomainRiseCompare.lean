import Gpt.FlatDomainFoldEquality

/-!
Test the normalized second Riesz mean at two thirds of the next
level. At that point the linear term in the completed square
cancels the first Riesz mean in Yang's inequality. Both resulting
bounds pass to pointwise spectral limits.
-/
noncomputable section
namespace FlatContainers.Riesz
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n j : ℕ} {z : ℝ}

lemma shifted_upper (M : Coordinates a) (hz : 0 < z)
    (hu : ∀ i, n ≤ i → z ≤ a (i+1)) :
    9*R₂ a n (2*z/3) ≤ n*z^2 := by
  have hh : R₂ a n (2*z/3) ≤
      ∑ i ∈ Finset.range n, ((s a z i)^2 - (2*z/3)*s a z i + (z/3)^2) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h : a (i+1) ≤ 2*z/3
    · have h' : a (i+1) ≤ z := h.trans (by linarith only [hz])
      rw [s,s,max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h')]
      exact le_of_eq (by ring)
    rw [s,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    linarith only [sq_nonneg (s a z i-z/3)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  have hy := M.yang hu
  unfold R₂ R₁ at hy
  linarith only [hh,hy]

lemma shifted_tangent (M : Coordinates a) (hz : 0 < z)
    (hu : ∀ i, n ≤ i → z ≤ a (i+1)) (hjn : j ≤ n) :
    (3*j-(n:ℝ))*z ≤ 6*total a j := by
  have h₁ : (∑ i ∈ Finset.range j, ((2*z/3)*(2*z/3-a (i+1)) - (z/3)^2)) ≤
      ∑ i ∈ Finset.range j, (s a (2*z/3) i)^2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hl : 2*z/3-a (i+1) ≤ s a (2*z/3) i := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left hl hz.le,sq_nonneg (s a (2*z/3) i-z/3)]
  have h₂ : (∑ i ∈ Finset.range j, (s a (2*z/3) i)^2) ≤ R₂ a n (2*z/3) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjn) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul] at h₁
  apply le_of_mul_le_mul_right _ hz
  unfold total
  linarith only [h₁,h₂,shifted_upper M hz hu]

lemma shifted_normalized (M : Coordinates a) (hz : 0 < a (n+1))
    (hu : ∀ i, n ≤ i → a (n+1) ≤ a (i+1)) :
    normalized a (n+1) (2*a (n+1)/3) ≤ 3*n/(8*a (n+1)) := by
  have hh : R₂ a (n+1) (2*a (n+1)/3) = R₂ a n (2*a (n+1)/3) := by
    have hl : 2*a (n+1)/3-a (n+1) ≤ 0 := by linarith only [hz]
    have he : s a (2*a (n+1)/3) n = 0 := max_eq_right hl
    rw [R₂,Finset.sum_range_succ,he]
    simp [R₂]
  unfold normalized
  rw [hh,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (shifted_upper M hz hu) hz.le]

theorem shifted_mean (M : Coordinates a) (hp : ∀ i, 1 ≤ i → 0 < a i)
    (ha : ∀ i k, 1 ≤ i → i ≤ k → a i ≤ a k)
    (hj : 1 ≤ j) (hjn : j ≤ n) (hr : 16*j ≤ 9*n) :
    32*(j:ℝ)^2*a (n+1) ≤ 81*n*total a j := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hh : 0 < total a j :=
    Finset.sum_pos (fun i _ => hp (i+1) (Nat.succ_pos _))
      ⟨0,Finset.mem_range.mpr hj⟩
  let μ := total a j / j
  have hm : 0 < μ := div_pos hh hj'
  have he : total a j = j*μ := (mul_div_cancel₀ _ hj'.ne').symm
  have hz := hp (n+1) (Nat.succ_pos _)
  have hu : ∀ i, n ≤ i → a (n+1) ≤ a (i+1) :=
    fun i hi => ha _ _ (Nat.succ_pos _) (Nat.succ_le_succ hi)
  have hi : 32*j*a (n+1) ≤ 81*n*μ := by
    rcases le_or_gt (3*μ) (2*a (n+1)/3) with h|h
    · have hu' : ∀ i, n+1 ≤ i → a (n+1) ≤ a (i+1) := fun i hi => hu i (by omega)
      have ht := normalized_mono M (mul_pos (by norm_num) hm : 0 < 3*μ) hu'
      have hl : 2*a (n+1)/3 ≤ a (n+1) := by linarith only [hz]
      have h₁ := tangent hm (hjn.trans (Nat.le_succ _)) he
      have h₂ := ht (left_mem_Icc.mpr (h.trans hl)) ⟨h,hl⟩ h
      have h₃ := h₁.trans (h₂.trans (shifted_normalized M hz hu))
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h₃
      linarith only [h₃]
    · have hr' : 16*(j:ℝ) ≤ 9*n := by exact_mod_cast hr
      linarith only [mul_le_mul_of_nonneg_left h.le hj'.le,
        mul_le_mul_of_nonneg_right hr' hm.le]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hi hj'.le]

theorem Exhaustion.shifted (h : Exhaustion a) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (3*j-(n:ℝ))*a (n+1) ≤ 6*total a j ∧
    (16*j ≤ 9*n → 32*(j:ℝ)^2*a (n+1) ≤ 81*n*total a j) := by
  obtain ⟨b,hb,hp,ha,hl⟩ := h
  have ht : Tendsto (fun m => total (b m) j) atTop (𝓝 (total a j)) :=
    tendsto_finsetSum _ (fun i _ => hl (i+1) (Nat.succ_pos _))
  constructor
  · apply le_of_tendsto_of_tendsto' ((hl (n+1) (Nat.succ_pos _)).const_mul (3*j-(n:ℝ)))
      (ht.const_mul (6:ℝ))
    exact fun m => shifted_tangent (hb m).some (hp m _ (Nat.succ_pos _))
      (fun i hi => ha m _ _ (Nat.succ_pos _) (Nat.succ_le_succ hi)) hjn
  · intro hr
    apply le_of_tendsto_of_tendsto' ((hl (n+1) (Nat.succ_pos _)).const_mul (32*(j:ℝ)^2))
      (ht.const_mul (81*n:ℝ))
    exact fun m => shifted_mean (hb m).some (hp m) (ha m) hj hjn hr

end FlatContainers.Riesz
#print axioms FlatContainers.Riesz.shifted_upper
#print axioms FlatContainers.Riesz.shifted_mean
#print axioms FlatContainers.Riesz.Exhaustion.shifted
end


/-!
A square-root form of the shifted comparison in the dense
regime. The level ratio improves strictly on the estimate with
coefficient three at every strictly smaller initial rank.
-/
noncomputable section
namespace FlatContainers.Riesz
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n j : ℕ} {z : ℝ}

lemma root_bound (M : Coordinates a) (hz : 0 < z)
    (hu : ∀ i, n ≤ i → z ≤ a (i+1)) (hjn : j ≤ n) :
    (2*j-Real.sqrt (j*(n:ℝ)))*z ≤ 3*total a j := by
  let t := 2*z/3
  have hc : R₁ a j t ^2 ≤ (j:ℝ)*R₂ a j t := by
    simpa only [Finset.card_range,R₁,R₂] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range j) (f := s a t))
  have hh : R₂ a j t ≤ R₂ a n t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjn) fun _ _ _ => sq_nonneg _
  have hb : 9*R₂ a j t ≤ n*z^2 :=
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 9)).trans (shifted_upper M hz hu)
  have he : 3*R₁ a j t ≤ Real.sqrt (j*(n:ℝ))*z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
    linarith only [hc,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) j)]
  have hs : (∑ i ∈ Finset.range j, (t-a (i+1))) ≤ R₁ a j t :=
    Finset.sum_le_sum fun _ _ => le_max_left _ _
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  unfold t at he hs
  unfold total
  linarith only [he,hs]

theorem Exhaustion.root (h : Exhaustion a) (hjn : j ≤ n) :
    (2*j-Real.sqrt (j*(n:ℝ)))*a (n+1) ≤ 3*total a j := by
  obtain ⟨b,hb,hp,ha,hl⟩ := h
  have ht : Tendsto (fun m => total (b m) j) atTop (𝓝 (total a j)) :=
    tendsto_finsetSum _ (fun i _ => hl (i+1) (Nat.succ_pos _))
  apply le_of_tendsto_of_tendsto'
    ((hl (n+1) (Nat.succ_pos _)).const_mul (2*j-Real.sqrt (j*(n:ℝ)))) (ht.const_mul (3:ℝ))
  exact fun m => root_bound (hb m).some (hp m _ (Nat.succ_pos _))
    (fun i hi => ha m _ _ (Nat.succ_pos _) (Nat.succ_le_succ hi)) hjn

theorem Exhaustion.improves (h : Exhaustion a) (hj : 1 ≤ j) (hjn : j < n)
    (hz : 0 < a (n+1)) : (j:ℝ)^2*a (n+1) < 3*n*total a j := by
  obtain ⟨ht,hs⟩ := h.shifted hj hjn.le
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rcases le_or_gt (16*j) (9*n) with hl|hl
  · have hh := hs hl
    linarith only [hh,mul_pos (sq_pos_of_pos hj') hz]
  · have h₁ : 0 < (n:ℝ)-j := sub_pos.mpr (by exact_mod_cast hjn)
    have h₂ : 0 < 2*(j:ℝ)-n := sub_pos.mpr (by exact_mod_cast (show n < 2*j by omega))
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n),
      mul_pos (mul_pos h₁ h₂) hz]

end FlatContainers.Riesz

namespace FlatContainers.Plane.Dirichlet.TwoShapes.Cap
open Real MeasureTheory Set Filter Variational Sob Metric Riesz

theorem ratios {U : Region} {j n : ℕ} (hu : Body U) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (2*j-Real.sqrt (j*(n:ℝ)))*eigen U (n+1) ≤ 3*total (eigen U) j ∧
    (16*j ≤ 9*n → 32*(j:ℝ)^2*eigen U (n+1) ≤ 81*n*total (eigen U) j) ∧
    (j < n → (j:ℝ)^2*eigen U (n+1) < 3*n*total (eigen U) j) := by
  have hc : Endpoint.S.Core H K :=
    coordinateCore (fun _ _ => rfl) Expansion.coordinates
  have h := hc.exhaustion hu
  exact ⟨h.root hjn,(h.shifted hj hjn).2,
    fun hl => h.improves hj hl (Endpoint.S.positive hu (Nat.succ_pos _))⟩

end FlatContainers.Plane.Dirichlet.TwoShapes.Cap
#print axioms FlatContainers.Riesz.Exhaustion.root
#print axioms FlatContainers.Riesz.Exhaustion.improves
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.ratios
end

