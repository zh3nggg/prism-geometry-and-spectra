import Gpt.YangDimensionEnvelope

/-!
Two-sided finite certificates, effective in the supercritical
dimensions where the Delannoy sequence ceases to optimize.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {N : ℕ} {K : ℝ} {F : ℕ → ℕ → ℝ}

def loss (c : ℝ) (N : ℕ) :=
  ((N:ℝ)+margin c)*(N:ℝ)^c/((N:ℝ)-c/2)^(1+c)

lemma before (hu : c ≤ 1) (hn : 0 < n) :
    c/2 < (n:ℝ) :=
  lt_of_lt_of_le (b := (1:ℝ)) (by linarith) (by exact_mod_cast hn)

theorem upper (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hk : law c a K)
    (hb : Leader c N b) (hN : 0 < N) : K^2 ≤ loss c N * estimate c b N ^ 2 := by
  have hn := before hu hN
  have hh := (after_prefix hc ha hk hn).trans
    (div_le_div_of_nonneg_right (envelope hc hu ha hb hN le_rfl) (weight_pos hn hc).le)
  have he := sub_pos.mpr hn
  unfold loss estimate
  unfold weight major at hh
  field_simp at hh ⊢
  linarith only [hh]

lemma margin_upper (hc : 0 < c) (hu : c ≤ 1) : margin c ≤ 9/2 := by
  have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2+c by linarith)
  unfold margin
  linarith only [hu,ht]

lemma power_bound (hc : 0 < c) (hu : c ≤ 1) (hn : 0 < n) :
    ((n:ℝ)/(n-c/2))^(1+c) ≤ (((n:ℝ)+1)/n)^2 := by
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := sub_pos.mpr (before hu hn)
  have he : (n:ℝ)/(n-c/2) ≤ ((n:ℝ)+1)/n := by
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith only [hl,hu,mul_le_mul_of_nonneg_left hu
      (show (0:ℝ) ≤ n+1 by positivity)]
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow (by positivity) he (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div (by positivity)).mpr (by linarith))
      (by linarith))

lemma loss_bound (hc : 0 < c) (hu : c ≤ 1) (hn : 0 < n) :
    loss c n ≤ (1+4/(n:ℝ))^2 := by
  have hp := sub_pos.mpr (before hu hn)
  have he : loss c n = ((n:ℝ)+margin c)/n*((n:ℝ)/(n-c/2))^(1+c) := by
    rw [loss,Real.div_rpow (by positivity) hp.le,Real.rpow_add (by positivity : 0 < (n:ℝ)),
      Real.rpow_one]
    field_simp
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [he]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (add_le_add_right (margin_upper hc hu) _) (Nat.cast_nonneg _))
    (power_bound hc hu hn) (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith only [hl,sq_nonneg (n:ℝ)]

lemma factor_upper (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hk : law c a K)
    (hb : Leader c N b) (hN : 0 < N) : K ≤ (1+4/(N:ℝ))*estimate c b N := by
  have he : 0 < estimate c b N :=
    mul_pos (by positivity) (readout_pos hb.good hN)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (upper hc hu ha hk hb hN).trans
    (mul_le_mul_of_nonneg_right (loss_bound hc hu hN) (sq_nonneg _))

/-- The upper and lower bounds use the same linear objective.
The relative width is at most 4/N, independently of the dimension. -/
theorem effective (hc : 0 < c) (hu : c ≤ 1) (ha : Best c a K) :
    ∃ F : ℕ → ℕ → ℝ, (∀ n, Leader c n (F n)) ∧
      (∀ m n, 0 < m → m < n → estimate c (F m) m < estimate c (F n) n) ∧
      (∀ n, 0 < n → 0 < estimate c (F n) n ∧ estimate c (F n) n < K ∧
        K^2 ≤ loss c n * estimate c (F n) n ^ 2 ∧
        K ≤ (1+4/(n:ℝ))*estimate c (F n) n) ∧
      Tendsto (fun n => estimate c (F n) n) atTop (𝓝 K) := by
  choose F hf using leader_exists hc
  refine ⟨F,hf,fun m n hm hi => mul_lt_mul_of_pos_left
    (improve hc hu (hf m).good hm hi (hf n)) (by positivity),?_,
    estimate_limit hc hu ha hf⟩
  intro n hn
  exact ⟨mul_pos (by positivity) (readout_pos (hf n).good hn),
    strict_lower hc hu ha (hf n).good hn,
    upper hc hu (relax ha.good) ha.limit (hf n) hn,
    factor_upper hc hu (relax ha.good) ha.limit (hf n) hn⟩

#print axioms effective
#print axioms upper
#print axioms certificate_lower
#print axioms envelope

end Certificate

end FlatContainers.Yang
end
