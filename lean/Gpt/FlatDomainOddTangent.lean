import Gpt.FlatDomainOddReserve

/-!
Second-order majorization by the odd rungs. The finite comparison
is restricted to the range through the next rung. The terminal
price in the shifted comparison automatically lies in this range.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n i j m : ℕ} {x z t : ℝ}

def stair (x : ℝ) (i : ℕ) := rung x (i-1)

lemma stair_apply (x : ℝ) (i : ℕ) : stair x (i+1) = rung x i := rfl

lemma rung_mono (hx : 0 < x) (hi : i ≤ j) : rung x i ≤ rung x j := by
  have hh : (i:ℝ) ≤ j := by exact_mod_cast hi
  unfold rung
  linarith only [mul_le_mul_of_nonneg_right hh hx.le]

lemma locate (x : ℝ) (t : ℝ) (m : ℕ) :
    ∃ k ≤ m, (k=0 ∨ (2*k-1)*x ≤ t) ∧ (k=m ∨ t ≤ rung x k) := by
  induction m with
  | zero => exact ⟨0,le_rfl,Or.inl rfl,Or.inl rfl⟩
  | succ m ih =>
    rcases le_total t (rung x m) with h|h
    · obtain ⟨k,hk,h₁,h₂⟩ := ih
      exact ⟨k,hk.trans (Nat.le_succ m),h₁,Or.inr (h₂.elim (fun he => he.symm ▸ h) id)⟩
    · refine ⟨m+1,le_rfl,Or.inr ?_,Or.inl rfl⟩
      unfold rung at h
      push_cast
      linarith only [h]

lemma lower_rung (hx : 0 < x) (hl : n=0 ∨ (2*n-1)*x ≤ t)
    (hi : i < n) : rung x i ≤ t := by
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i+1 ≤ n from hi)
  unfold rung
  linarith only [hl.resolve_left (by omega),mul_le_mul_of_nonneg_right h hx.le]

lemma truncate (hx : 0 < x) (hn : n ≤ m) (hr : n=m ∨ t ≤ rung x n) :
    R₂ (stair x) m t = R₂ (stair x) n t := by
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro i hi hin
  have hi' := Finset.mem_range.mp hi
  have hin' := Nat.le_of_not_gt (mt Finset.mem_range.mpr hin)
  have he : t ≤ stair x (i+1) :=
    (hr.resolve_left (by omega)).trans (rung_mono hx hin')
  simp [s,max_eq_right (sub_nonpos.mpr he)]

lemma first_moment (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (∑ i ∈ Finset.range n, (t-rung (a 1) i)*gap a i) =
      2*a 1*balance a n + (t-rung (a 1) n)*deficit a n := by
  induction n with
  | zero => simp [balance,deficit]
  | succ n ih =>
    have hd : deficit a (n+1) = deficit a n + gap a n := Finset.sum_range_succ _ _
    have hb : balance a (n+1) = balance a n + deficit a (n+1) := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ,ih,hb,hd]
    unfold rung
    push_cast
    ring

lemma tangent_nonneg (ha : Admissible a m) (hn : n ≤ m)
    (hl : n=0 ∨ (2*n-1)*a 1 ≤ t) (hr : t ≤ rung (a 1) n) :
    0 ≤ ∑ i ∈ Finset.range n, (t-rung (a 1) i)*gap a i := by
  rcases hl with rfl|hl
  · simp
  rw [first_moment]
  obtain ⟨hb,hd,_⟩ := invariant ha (hn.trans (Nat.le_succ _))
  have h₁ := mul_le_mul_of_nonpos_left hd (sub_nonpos.mpr hr)
  have h₂ := mul_le_mul_of_nonneg_right hl hb
  unfold rung at h₁ ⊢
  linarith only [h₁,h₂]

lemma pointwise (h : rung x i ≤ t) (v : ℝ) :
    (t-rung x i)^2 + 2*((t-rung x i)*(rung x i-v)) ≤ (max (t-v) 0)^2 := by
  have hv := mul_le_mul_of_nonneg_left (le_max_left (t-v) 0) (sub_nonneg.mpr h)
  linarith only [hv,sq_nonneg (max (t-v) 0 - (t-rung x i))]

theorem comparison (ha : Admissible a m) (ht : t ≤ rung (a 1) m) :
    R₂ (stair (a 1)) m t ≤ R₂ a m t := by
  obtain ⟨n,hn,hl,hr⟩ := locate (a 1) t m
  have hr' : t ≤ rung (a 1) n := hr.elim (fun h => h.symm ▸ ht) id
  rw [truncate ha.1 hn hr]
  have h₀ : R₂ a n t ≤ R₂ a m t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ => sq_nonneg _
  have h₁ : (∑ i ∈ Finset.range n, (s (stair (a 1)) t i ^2 +
      2*((t-rung (a 1) i)*gap a i))) ≤ R₂ a n t := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have h := lower_rung ha.1 hl (Finset.mem_range.mp hi)
    have he : s (stair (a 1)) t i = t-rung (a 1) i := max_eq_left (sub_nonneg.mpr h)
    rw [he]
    exact pointwise h (a (i+1))
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h₁
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (tangent_nonneg ha hn hl hr'))).trans (h₁.trans h₀)

lemma second (ha : Admissible a m) (hz : 0 < a (m+1)) (hm : 1 ≤ m) :
    m*a (m+1) ≤ 3*total a m := by
  have hh := ha.2 m le_rfl
  rw [expand] at hh
  have h : total a m ^2 ≤ (m:ℝ)*squareSum a m := by
    simpa only [Finset.card_range,total,squareSum] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := fun i => a (i+1)))
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  by_contra! h₁
  have h₂ : 0 < m*a (m+1) - total a m := by linarith only [mul_pos hp hz,h₁]
  linarith only [mul_pos h₂ (sub_pos.mpr h₁),mul_nonpos_of_nonneg_of_nonpos hp.le hh,h]

lemma covers (ha : Admissible a m) (hz : 0 < a (m+1)) (hm : 1 ≤ m) :
    2*a (m+1)/3 ≤ rung (a 1) m := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht := partial_sum ha (Nat.le_succ m)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hp)
  unfold rung
  linarith only [ht,second ha hz hm,mul_le_mul_of_nonneg_right hp ha.1.le,ha.1]

def shifted (a : ℕ → ℝ) (m : ℕ) (z : ℝ) :=
  ∑ i ∈ Finset.range m, (2*z/3-a (i+1))^2

lemma completion (a : ℕ → ℝ) (m : ℕ) (z : ℝ) :
    9*shifted a m z = m*z^2 + 3*polynomial a m z := by
  induction m with
  | zero => simp [shifted,polynomial]
  | succ m ih =>
    unfold shifted polynomial at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    linarith only [ih]

theorem terminal (ha : Admissible a m) (hz : 0 < a (m+1)) (hm : 1 ≤ m) :
    9*R₂ (stair (a 1)) m (2*a (m+1)/3) ≤ m*a (m+1)^2 := by
  have h₁ := comparison ha (covers ha hz hm)
  have h₂ : R₂ a m (2*a (m+1)/3) ≤ shifted a m (a (m+1)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold s
    rcases le_total 0 (2*a (m+1)/3-a (i+1)) with hh|hh
    · rw [max_eq_left hh]
    rw [max_eq_right hh,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  linarith only [h₁,h₂,completion a m (a (m+1)),ha.2 m le_rfl]

end FlatContainers.Riesz.Ladder
#print axioms FlatContainers.Riesz.Ladder.comparison
#print axioms FlatContainers.Riesz.Ladder.terminal
