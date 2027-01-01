import Gpt.FlatDomainOddContact
import Gpt.FlatDomainOddFixed

/-!
Ground-state improvement of the shifted Riesz comparison. The
first three levels are used separately before normalization.
The proof is stable under pointwise limits at the physical end.
-/

noncomputable section
namespace FlatContainers.Riesz.Ladder.Ground
open Real Set Filter Topology

variable {a : ℕ → ℝ} {m n : ℕ} {u x y z : ℝ}

lemma tangent_entry (hu : 3*x ≤ u) (y : ℝ) :
    (u-3*x)^2 + 2*(u-3*x)*(3*x-y) ≤ max (u-y) 0 ^ 2 := by
  have hh := mul_le_mul_of_nonneg_left (le_max_left (u-y) 0) (sub_nonneg.mpr hu)
  linarith only [hh,sq_nonneg (max (u-y) 0 - (u-3*x))]

lemma three (ha : 0 < a 1) (hs : a 2+a 3 ≤ 6*a 1) (hn : 3 ≤ n)
    (hu : 3*a 1 ≤ u) :
    (u-a 1)^2 + 2*(u-3*a 1)^2 ≤ R₂ a n u := by
  have h : R₂ a 3 u ≤ R₂ a n u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ => sq_nonneg _
  apply le_trans _ h
  norm_num [R₂,Finset.sum_range_succ,s]
  rw [max_eq_left (show 0 ≤ u-a 1 by linarith)]
  linarith only [tangent_entry hu (a 2),tangent_entry hu (a 3),
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu)]

lemma start (ha : 0 < a 1) (hs : a 2+a 3 ≤ 6*a 1) (hn : 3 ≤ n) :
    72/(361*a 1) ≤ normalized a n (19*a 1/3) := by
  have hh := three ha hs hn (show 3*a 1 ≤ 19*a 1/3 by linarith)
  unfold normalized
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh ha.le]

lemma large (M : Coordinates a) (ha : 0 < a 1) (hs : a 2+a 3 ≤ 6*a 1)
    (hm : 6 ≤ m) (hz : 0 < a (m+1))
    (hf : ∀ i, m ≤ i → a (m+1) ≤ a (i+1)) :
    192*a (m+1) ≤ 361*m*a 1 := by
  rcases le_or_gt (19*a 1/3) (2*a (m+1)/3) with h|h
  · have hf' : ∀ i, m+1 ≤ i → a (m+1) ≤ a (i+1) := fun i hi => hf i (by omega)
    have ht := normalized_mono M (show 0 < 19*a 1/3 by positivity) hf'
    have hl : 2*a (m+1)/3 ≤ a (m+1) := by linarith only [hz]
    have h₁ := start ha hs (by omega : 3 ≤ m+1)
    have h₂ := ht (left_mem_Icc.mpr (h.trans hl)) ⟨h,hl⟩ h
    have h₃ := h₁.trans (h₂.trans (shifted_normalized M hz hf))
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h₃
    linarith only [h₃]
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_right hm' ha.le,h,ha]

lemma third (hs : y+z ≤ 6*x) (hx : 0 < x)
    (hy : (z-x)*(z-3*x)+(z-y)*(z-3*y) ≤ 0) :
    9*z ≤ 37*x := by
  by_contra! h
  have h₁ := mul_nonneg (show 0 ≤ 6*x-y-z by linarith) (show 0 ≤ 7*z-3*y-18*x by linarith)
  have h₂ := mul_pos (show 0 < 9*z-37*x by linarith) (show 0 < z-3*x by linarith)
  linarith only [hy,h₁,h₂]

lemma short (hn : 3 ≤ m) (hm : m ≤ 5) (hx : 0 < x)
    (hy : 9*x ≤ 2*z → (12-(m:ℝ))*z^2-84*x*z+171*x^2 ≤ 0) :
    9*z ≤ 19*m*x := by
  by_contra! h
  have hn' : (3:ℝ) ≤ m := by exact_mod_cast hn
  specialize hy (by linarith only [h,mul_le_mul_of_nonneg_right hn' hx.le,hx])
  have h₁ := mul_pos (show 0 < 9*z-19*m*x by linarith) (show 0 < z-3*x by
    linarith only [h,mul_le_mul_of_nonneg_right hn' hx.le,hx])
  have h₂ := mul_pos hx (show 0 < 9*z-19*m*x by linarith)
  interval_cases m <;> norm_num at hy h₁ h₂ <;>
    linarith only [hy,h₁,h₂,sq_nonneg x]

lemma short_bound (M : Coordinates a) (ha : 0 < a 1) (hs : a 2+a 3 ≤ 6*a 1)
    (hn : 3 ≤ m) (hm : m ≤ 5) (hz : 0 < a (m+1))
    (hf : ∀ i, m ≤ i → a (m+1) ≤ a (i+1)) :
    9*a (m+1) ≤ 19*m*a 1 := by
  apply short hn hm ha
  intro h
  have hh := three ha hs hn (show 3*a 1 ≤ 2*a (m+1)/3 by linarith only [h])
  linarith only [hh,shifted_upper M hz hf]

end FlatContainers.Riesz.Ladder.Ground
end


/-!
Physical Dirichlet levels stay uniformly below the exact numerical
envelope at every rank from the third onwards.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Odd
open Real MeasureTheory Set Filter Variational Sob Metric Riesz Riesz.Ladder
open Expansion.Pull

variable {U : Region} {m : ℕ}

theorem third (hu : Body U) : 9*eigen U 3 ≤ 37*eigen U 1 := by
  apply Ground.third (ashbaugh_benguria hu) (yang hu 2).1
  have hh := (yang hu 2).2 2 le_rfl
  simpa only [polynomial,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using hh

lemma transfer {a b : ℝ} (hu : Body U) (m : ℕ)
    (h : ∀ V, Body V → Bornology.IsBounded V → a*eigen V (m+1) ≤ b*eigen V 1) :
    a*eigen U (m+1) ≤ b*eigen U 1 := by
  obtain ⟨c,hc⟩ := hu.inhabited
  apply le_of_tendsto_of_tendsto' ((exhaustion hu (m+1) c hc).const_mul a)
    ((exhaustion hu 1 c hc).const_mul b)
  intro k
  have hv : Body (U ∩ ball c ((k:ℝ)+1)) :=
    ⟨hu.toRegular.subset inter_subset_left (hu.opens.inter isOpen_ball),
      ⟨c,hc,mem_ball_self (by positivity)⟩⟩
  exact h _ hv (isBounded_ball.subset inter_subset_right)

theorem large (hu : Body U) (hm : 6 ≤ m) :
    192*eigen U (m+1) ≤ 361*m*eigen U 1 := by
  refine transfer hu m (fun V hv hV => ?_)
  exact Ground.large (Expansion.coordinates hv hV).some (yang hv m).1
    (bounded hv hV) hm (Endpoint.S.positive hv (Nat.succ_pos m))
    (fun _ hi => ordered hv (Nat.succ_le_succ hi))

theorem uniform (hu : Body U) (hm : 2 ≤ m) :
    9*eigen U (m+1) ≤ 19*m*eigen U 1 := by
  have hh := (yang hu m).1
  rcases hm.eq_or_lt with he|hl
  · subst m
    norm_num
    linarith only [hh,third hu]
  rcases le_or_gt 6 m with hj|hj
  · linarith only [large hu hj,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hh.le]
  refine transfer hu m (fun V hv hV => ?_)
  exact Ground.short_bound (Expansion.coordinates hv hV).some (yang hv m).1
    (bounded hv hV) hl (by omega) (Endpoint.S.positive hv (Nat.succ_pos m))
    (fun _ hi => ordered hv (Nat.succ_le_succ hi))

theorem separation (hu : Body U) (hm : 2 ≤ m) :
    IsGreatest (values m) (root m) ∧ eigen U (m+1) < root m*eigen U 1 := by
  have h₀ : 1 ≤ m := by omega
  have h₁ : 9*(m:ℝ)/4 < root m := strict_left h₀
  have hx := (yang hu m).1
  have hm' : (0:ℝ) < m := by exact_mod_cast h₀
  refine ⟨coordinate_maximum h₀,?_⟩
  linarith only [uniform hu hm,mul_lt_mul_of_pos_right h₁ hx,mul_pos hm' hx]

end FlatContainers.Plane.Dirichlet.Odd
#print axioms FlatContainers.Plane.Dirichlet.Odd.third
#print axioms FlatContainers.Plane.Dirichlet.Odd.large
#print axioms FlatContainers.Plane.Dirichlet.Odd.uniform
#print axioms FlatContainers.Plane.Dirichlet.Odd.separation
end

