import Gpt.FlatDomainPhaseRate

/-!
One formula supplies all ranks from twelve on. Rationalizing the disk
bound at energy four times the next index removes the reciprocal. The
resulting square-root remainder is also sufficient for the finite
comparison at fractional orders.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset

def reserve (x : ℝ) := 0.82*√(x+1)-2.39

lemma reserve_low {k : ℕ} (hk : 12 ≤ k) : 0.15*√(k:ℝ) ≤ reserve k := by
  have ha : 12 ≤ (k:ℝ) := by exact_mod_cast hk
  have hh : 3.6 ≤ √((k:ℝ)+1) := Real.le_sqrt_of_sq_le (by linarith)
  unfold reserve
  linarith only [hh,Real.sqrt_le_sqrt (show (k:ℝ) ≤ k+1 by linarith)]

lemma reserve_high {k : ℕ} (hk : 1000 ≤ k) : 0.70*√(k:ℝ) ≤ reserve k := by
  have ha : 1000 ≤ (k:ℝ) := by exact_mod_cast hk
  have hh : 30 ≤ √((k:ℝ)+1) := Real.le_sqrt_of_sq_le (by linarith)
  unfold reserve
  linarith only [hh,Real.sqrt_le_sqrt (show (k:ℝ) ≤ k+1 by linarith)]

lemma reserve_mid {k : ℕ} (hk : 12 ≤ k) (hk' : k < 1000) :
    0.022*k+0.1 < reserve k := by
  have ha : 12 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb : (k:ℝ) < 1000 := by exact_mod_cast hk'
  have hl : 3.6 ≤ √((k:ℝ)+1) := Real.le_sqrt_of_sq_le (by linarith)
  have hu : √((k:ℝ)+1) ≤ 32 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  unfold reserve
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,
    Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)+1)]

lemma reserve_fee {k p ρ : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) (hr : ρ ≤ 1/20)
    (hs : p ≤ 2*k*(k+1)+k*reserve k) :
    √(ρ*k*p)+ρ*k ≤ (k+1)*(0.33*√(k+1)+0.05) := by
  have hv : reserve k ≤ 0.1*(k+1) := by
    unfold reserve
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ k+1),sq_nonneg (√(k+1)-4.1)]
  have hw : p ≤ 2.1*(k+1)^2 := by
    linarith only [hs,hk,mul_le_mul_of_nonneg_left hv hk]
  have hg : ρ*k ≤ 0.05*(k+1) := by
    linarith only [mul_le_mul_of_nonneg_right hr hk]
  have hu : √(ρ*k*p) ≤ 0.33*(k+1)*√(k+1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul hg hw hp (by positivity),pow_nonneg (by positivity : 0 ≤ k+1) 3]
  linarith only [hg,hu]

lemma disk_rate {k : ℝ} (hk : 0 ≤ k) :
    (k+1)*(1.15*√(k+1)-1/3) ≤ (4*(k+1))^2/(4*(1+√(1+3*(4*(k+1))))) := by
  let z := √(1+3*(4*(k+1)))
  have hz : z^2 = 1+3*(4*(k+1)) := Real.sq_sqrt (by positivity)
  have hz' : 0 ≤ z := Real.sqrt_nonneg _
  have hh : 3.45*√(k+1) ≤ z := by
    apply le_of_sq_le_sq _ hz'
    rw [mul_pow,Real.sq_sqrt (by positivity),hz]
    linarith
  have heq : (4*(k+1))^2/(4*(1+z)) = (k+1)*(z-1)/3 := by
    apply (div_eq_iff (by positivity)).mpr
    linarith only [congrArg (fun t => (k+1)*t) hz]
  change _ ≤ (4*(k+1))^2/(4*(1+z))
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ k+1 by positivity)]

namespace Bridge
variable {L : Ladder} {D : ℝ → ℝ} {ρ : ℝ} (b : Bridge L D ρ)
include b

theorem reserve_pre (k : ℕ) (hk : 12 ≤ k) :
    2*k*(k+1:ℝ)+k*reserve k ≤ L.pre k := by
  have hx : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hp : 0 < 4*((k:ℝ)+1) := by positivity
  have ht := (disk_rate hx).trans ((b.lower _ hp).trans (b.forward _ hp k))
  by_contra! h
  have hf := reserve_fee hx (L.pre_pos _) b.range.2 h.le
  have hv : 0 ≤ reserve k := le_trans (by positivity) (reserve_low hk)
  unfold reserve at h hv
  linarith only [ht,hf,h,hv,hx]

theorem sum (k : ℕ) (hk : 12 ≤ k) :
    2*k*(k+1:ℝ)+0.15*k*√(k:ℝ) ≤ L.pre k := by
  linarith only [b.reserve_pre _ hk,mul_le_mul_of_nonneg_left (reserve_low hk) (Nat.cast_nonneg (α:=ℝ) k)]

theorem base (h : ∀ k : ℕ, k ≤ 11 → 2*k*(k+1:ℝ) ≤ L.pre k) : L.Base := by
  constructor
  · intro k
    by_cases hk : k ≤ 11
    · exact h k hk
    exact (le_add_of_nonneg_right (by positivity)).trans (b.sum _ (by omega))
  · intro k hk
    linarith only [b.reserve_pre k (by omega),
      mul_le_mul_of_nonneg_left (reserve_high hk) (Nat.cast_nonneg (α:=ℝ) k)]

end Bridge
end FlatContainers.Phase

