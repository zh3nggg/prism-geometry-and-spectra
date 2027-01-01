import Gpt.FlatDomainMultiEntry

/-!
The initial-mean form of the planar Riesz comparison. The tangent
to the square of the positive part at 2μ gives the starting value
on the first j entries when μ is their mean. Pointwise exhaustion
therefore suffices on an arbitrary finite-area open set.
-/
noncomputable section
namespace FlatContainers.Riesz
open Real Set Filter Topology

variable {a : ℕ → ℝ} {μ : ℝ} {j n : ℕ}

def total (a : ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.range j, a (i+1)

lemma tangent (hp : 0 < μ) (hj : j ≤ n) (h : total a j = j*μ) :
    4*j/(27*μ) ≤ normalized a n (3*μ) := by
  have ha : (∑ i ∈ Finset.range j, (4*μ*(3*μ-a (i+1)) - (2*μ)^2)) ≤
      ∑ i ∈ Finset.range j, s a (3*μ) i ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hl : 3*μ-a (i+1) ≤ s a (3*μ) i := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left hl hp.le,sq_nonneg (s a (3*μ) i - 2*μ)]
  have hb : (∑ i ∈ Finset.range j, s a (3*μ) i ^ 2) ≤ R₂ a n (3*μ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun _ _ _ => sq_nonneg _
  have hc := ha.trans hb
  unfold total at h
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul,h] at hc
  unfold normalized
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc hp.le]

theorem mean_ratio (M : Coordinates a) (hp : ∀ i, 1 ≤ i → 0 < a i)
    (ha : ∀ i k, 1 ≤ i → i ≤ k → a i ≤ a k)
    (hj : 1 ≤ j) (hjn : j ≤ n) : (j:ℝ)^2*a n ≤ 3*n*total a j := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hh : 0 < total a j :=
    Finset.sum_pos (fun i _ => hp (i+1) (Nat.succ_pos _))
      ⟨0,Finset.mem_range.mpr hj⟩
  let μ := total a j / j
  have hm : 0 < μ := div_pos hh hj'
  have he : total a j = j*μ := (mul_div_cancel₀ _ hj'.ne').symm
  have hr : (j:ℝ)*a n ≤ 3*n*μ := by
    apply Envelope.ratio hm hj' (by exact_mod_cast hjn)
    intro h
    have hu : ∀ i, n ≤ i → a n ≤ a (i+1) :=
      fun i hi => ha _ _ (hj.trans hjn) (hi.trans (Nat.le_succ _))
    have ht := normalized_mono M (mul_pos (by norm_num) hm : 0 < 3*μ) hu
    exact (tangent hm hjn he).trans
      ((ht (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h).trans
        (endpoint M (hp n (hj.trans hjn)) hu))
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hr hj'.le]

theorem Exhaustion.mean_ratio (h : Exhaustion a) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (j:ℝ)^2*a n ≤ 3*n*total a j := by
  obtain ⟨b,hb,hp,ha,hl⟩ := h
  have ht : Tendsto (fun m => total (b m) j) atTop (𝓝 (total a j)) :=
    tendsto_finsetSum _ (fun i _ => hl (i+1) (Nat.succ_pos _))
  apply le_of_tendsto_of_tendsto' ((hl n (hj.trans hjn)).const_mul ((j:ℝ)^2))
    (ht.const_mul (3*n:ℝ))
  exact fun m => Riesz.mean_ratio (hb m).some (hp m) (ha m) hj hjn

end FlatContainers.Riesz
#print axioms FlatContainers.Riesz.Exhaustion.mean_ratio
end


/-!
At high terminal energy a single low second level forces an
improved lower bound at every other index of the spectrum.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

open Riesz

def high (n : ℕ) := 6*π^2*n

theorem cumulative (hu : Body U) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hh : high n ≤ eigen U n) : 2*π^2*j^2 ≤ total (eigen U) j := by
  have hc : Endpoint.S.Core H K :=
    coordinateCore (fun _ _ => rfl) Expansion.coordinates
  have ht : (j:ℝ)^2*eigen U n ≤ 3*n*total (eigen U) j :=
    (hc.exhaustion hu).mean_ratio hj hjn
  have hn : 0 < (n:ℝ) := by exact_mod_cast (hj.trans hjn)
  apply le_of_mul_le_mul_left _ hn
  unfold high at hh
  linarith only [ht,mul_le_mul_of_nonneg_left hh (sq_nonneg (j:ℝ))]

lemma first_two (hu : Body U) (hn : 2 ≤ n) (hh : high n ≤ eigen U n)
    (hl : eigen U 2 < 5*π^2) :
    3*π^2 < eigen U 1 ∧ 4*π^2 ≤ eigen U 2 := by
  have ht := cumulative hu (show 1 ≤ 2 by decide) hn hh
  norm_num [total,Finset.sum_range_succ] at ht
  constructor <;> linarith only [ht,hl,ordered hu (show 1 ≤ 2 by decide)]

lemma tail (hu : Body U) (hj : 3 ≤ j) (hjn : j ≤ n)
    (hh : high n ≤ eigen U n) (hl : eigen U 2 < 5*π^2) :
    (2*j+2)*π^2 < eigen U j := by
  have h1 := (ordered hu (show 1 ≤ 2 by decide)).trans_lt hl
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  have he : total (eigen U) j = eigen U 1 + eigen U 2 +
      ∑ i ∈ Finset.range m, eigen U (2+i+1) := by
    rw [total,hm,Finset.sum_range_add]
    norm_num [Finset.sum_range_succ]
  have hs : (∑ i ∈ Finset.range m, eigen U (2+i+1)) ≤
      ∑ _ ∈ Finset.range m, eigen U j := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    exact ordered hu (by omega)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have ht := cumulative hu (show 1 ≤ j by omega) hjn hh
  rw [he] at ht
  have hm' : (j:ℝ) = 2+m := by exact_mod_cast hm
  have hp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) m)
  rw [hm'] at ht ⊢
  linarith only [ht,hs,h1,hl,mul_le_mul_of_nonneg_right hp (sq_nonneg π)]

end FlatContainers.Plane.Dirichlet.TwoShapes
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.cumulative
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.tail
end
