import Gpt.FlatDomainDerivative

/-!
Comparison of the second Riesz mean at 3aⱼ and aₙ, giving the planar
ratio (23). Passing to a pointwise spectral limit is also included.
-/
noncomputable section
namespace FlatContainers.Riesz
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n j : ℕ}

lemma endpoint (M : Coordinates a) (hn : 0 < a n)
    (ha : ∀ i, n ≤ i → a n ≤ a (i+1)) :
    normalized a n (a n) ≤ 4*n/(9*a n) := by
  have hh := M.yang ha
  have hc : R₁ a n (a n)^2 ≤ (n:ℝ)*R₂ a n (a n) := by
    simpa only [Finset.card_range,R₁,R₂] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := s a (a n)))
  have h₀ : 0 ≤ R₂ a n (a n) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 9*R₂ a n (a n) ≤ 4*n*(a n)^2 := by
    rcases h₀.eq_or_lt with h|h
    · rw [← h,mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ h
    have hu := pow_le_pow_left₀ (mul_nonneg (by norm_num) h₀) hh 2
    have hv := mul_le_mul_of_nonneg_left hc (sq_nonneg (a n))
    linarith only [hu,hv]
  unfold normalized
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb hn.le]

lemma initial (hj : 0 < a j) (hjn : j ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ j → a i ≤ a j) :
    4*j/(27*a j) ≤ normalized a n (3*a j) := by
  have h₁ : ∑ _ ∈ Finset.range j, (2*a j)^2 ≤
      ∑ i ∈ Finset.range j, s a (3*a j) i ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have ht := ha (i+1) (Nat.succ_pos _) (Finset.mem_range.mp hi)
    apply pow_le_pow_left₀ (by positivity)
    exact le_trans (by linarith only [ht]) (le_max_left (3*a j-a (i+1)) 0)
  have h₂ : (∑ i ∈ Finset.range j, s a (3*a j) i ^ 2) ≤ R₂ a n (3*a j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjn) fun _ _ _ => sq_nonneg _
  have hh := h₁.trans h₂
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  unfold normalized
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hj.le]

theorem ratio (M : Coordinates a) (hp : ∀ i, 1 ≤ i → 0 < a i)
    (ha : ∀ i k, 1 ≤ i → i ≤ k → a i ≤ a k)
    (hj : 1 ≤ j) (hjn : j ≤ n) : (j:ℝ)*a n ≤ 3*n*a j := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hn := hj.trans hjn
  apply Envelope.ratio (hp j hj) hj' (by exact_mod_cast hjn)
  intro h
  have hu : ∀ i, n ≤ i → a n ≤ a (i+1) :=
    fun i hi => ha _ _ hn (hi.trans (Nat.le_succ _))
  have hm := normalized_mono M (mul_pos (by norm_num) (hp j hj) : 0 < 3*a j) hu
  exact (initial (hp j hj) hjn (fun i hi hi' => ha i j hi hi')).trans
    ((hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h).trans (endpoint M (hp n hn) hu))

def Exhaustion (a : ℕ → ℝ) : Prop :=
  ∃ b : ℕ → ℕ → ℝ,
    (∀ m, Nonempty (Coordinates (b m))) ∧
    (∀ m i, 1 ≤ i → 0 < b m i) ∧
    (∀ m i k, 1 ≤ i → i ≤ k → b m i ≤ b m k) ∧
    ∀ i, 1 ≤ i → Tendsto (fun m => b m i) atTop (𝓝 (a i))

theorem Exhaustion.ratio (h : Exhaustion a) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (j:ℝ)*a n ≤ 3*n*a j := by
  obtain ⟨b,hb,hp,ha,hl⟩ := h
  apply le_of_tendsto_of_tendsto' ((hl n (hj.trans hjn)).const_mul (j:ℝ))
    ((hl j hj).const_mul (3*n:ℝ))
  intro m
  exact Riesz.ratio (hb m).some (hp m) (ha m) hj hjn

end FlatContainers.Riesz
#print axioms FlatContainers.Riesz.Exhaustion.ratio
