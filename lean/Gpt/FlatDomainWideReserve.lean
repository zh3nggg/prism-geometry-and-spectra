import Gpt.FlatDomainWideControl

/-!
Two distinct estimates for the price of changing phase. A quadratic
price suffices at the small indices. For the other indices we use the
square root bound with a coefficient depending on a single threshold.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real Finset

variable {L : Ladder} {D : ℝ → ℝ} {ρ E x t s : ℝ} {k : ℕ}

def extra (x : ℝ) := 0.014*x+0.09

def claim (L : Ladder) (k : ℕ) (a : ℝ) :=
  2*k*(k+1:ℝ)+a*k*√(k:ℝ) ≤ L.pre k

lemma disk {x : ℝ} (hx : 0 ≤ x) :
    (4*(x+1))^2/(4*(1+√(1+3*(4*(x+1))))) = (x+1)*(√(12*x+13)-1)/3 := by
  rw [show 1+3*(4*(x+1)) = 12*x+13 by ring]
  apply (div_eq_iff (by positivity)).mpr
  linarith only [congrArg (fun t => (x+1)*t)
    (Real.sq_sqrt (by positivity : 0 ≤ 12*x+13))]

lemma compensation {x a l p c : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hl : 0 < l) (hc : 0 ≤ c) (hu : l^2 ≤ x) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/10)
    (hp : p ≤ 2*x*(x+1)+a*x*√x) (hd : 0.1*(2+a/l) ≤ c^2) :
    √(ρ*x*p)+ρ*x/3 ≤ c*x*√(x+1)+x/30 := by
  have hw : l ≤ √x := Real.le_sqrt_of_sq_le hu
  have hf : √x ≤ (x+1)/l := by
    rw [le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg x),Real.sq_sqrt hx]
  have hk : p ≤ (2+a/l)*x*(x+1) := by
    refine hp.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (show 0 ≤ a*x by
      positivity))).trans_eq ?_)
    ring
  have hs : √(ρ*x*p) ≤ c*x*√(x+1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_left hk (mul_nonneg hr hx)).trans ?_
    have hh := (mul_le_mul_of_nonneg_right hr'
      (show 0 ≤ 2 + a/l by positivity)).trans (by linarith only [hd] :
      1/10*(2+a/l) ≤ c^2)
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ x^2*(x+1) by positivity)]
  linarith only [hs,mul_le_mul_of_nonneg_right hr' hx]

namespace Control
variable (h : Control L D ρ)
include h

lemma basic (k : ℕ) :
    ((k:ℝ)+1)*(√(12*(k:ℝ)+13)-7)/3 ≤ L.pre k - 2*k*(k+1:ℝ)+cost L ρ k := by
  have hp : 0 < 4*((k:ℝ)+1) := by positivity
  have hh := (h.lower _ hp).trans (h.forward _ hp k)
  rw [disk (Nat.cast_nonneg k)] at hh
  linarith only [hh]

lemma small_bound (k : ℕ) (hk : 5 ≤ k) (hm : k ≤ 17) :
    2*k*(k+1:ℝ)+7*(k:ℝ)^2/60-0.15*k-1/3 ≤ L.pre k := by
  have hl : 5 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu : (k:ℝ) ≤ 17 := by exact_mod_cast hm
  have hr : 0.5*k+6 ≤ √(12*(k:ℝ)+13) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl]
  have hf : cost L ρ k ≤ (k:ℝ)*(3*k-1)/60 := by
    apply le_trans (min_le_left _ _)
    have ht : 0 ≤ (k:ℝ)*(3*k-1) := by have : (0:ℝ) ≤ k := Nat.cast_nonneg _; nlinarith
    linarith only [mul_le_mul_of_nonneg_right h.range.2 ht]
  linarith only [h.basic k,hf,mul_le_mul_of_nonneg_left hr (show 0 ≤ (k:ℝ)+1 by positivity)]

lemma high {a l p c : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hc : 0 ≤ c)
    (hu : l^2 ≤ (k:ℝ)) (hw : p^2 ≤ (k:ℝ)+1) (hd : 0.1*(2+a/l) ≤ c^2)
    (hb : 0 ≤ 1.1545-a-c) (ht : 71/30 ≤ (1.1545-a-c)*p) :
    claim L k a := by
  unfold claim
  by_contra! hno
  have hr : 3*1.1545*√((k:ℝ)+1) ≤ √(12*(k:ℝ)+13) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hf : cost L ρ k ≤ c*k*√((k:ℝ)+1)+(k:ℝ)/30 :=
    (min_le_right _ _).trans (compensation (Nat.cast_nonneg _) ha hl hc hu
      h.range.1 h.range.2 hno.le hd)
  have he := ht.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hw) hb)
  have hv := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (k:ℝ) ≤ k+1 by linarith))
    (show 0 ≤ a*k by positivity)
  have hi : 0 ≤ (a+c)*√((k:ℝ)+1) := by positivity
  linarith only [h.basic k,hno,hv,hf,hi,he,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ (k:ℝ)+1 by positivity)]

lemma modest (hk : 6 ≤ k) : claim L k 0.15 := by
  by_cases hm : k ≤ 17
  · have hl : 6 ≤ (k:ℝ) := by exact_mod_cast hk
    have hh : √(k:ℝ) ≤ k/2 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    unfold claim
    linarith only [h.small_bound k (by omega) hm,hl,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) k)]
  have hs : 18 ≤ (k:ℝ) := by exact_mod_cast Nat.lt_of_not_ge hm
  apply h.high (l:=4) (p:=4.35) (c:=0.452) <;> norm_num <;> linarith

lemma hundreds (hk : 100 ≤ k) : claim L k 0.46 := by
  have hs : 100 ≤ (k:ℝ) := by exact_mod_cast hk
  apply h.high (l:=10) (p:=10) (c:=0.453) <;> norm_num <;> linarith

lemma thousands (hk : 1000 ≤ k) : claim L k 0.63 := by
  have hs : 1000 ≤ (k:ℝ) := by exact_mod_cast hk
  apply h.high (l:=31.62) (p:=31.63) (c:=0.4495) <;> norm_num <;> linarith

lemma reserve (hk : 2000 ≤ k) : claim L k 0.65 := by
  have hs : 2000 ≤ (k:ℝ) := by exact_mod_cast hk
  apply h.high (l:=44) (p:=44) (c:=0.449) <;> norm_num <;> linarith

lemma core_mid (hk : 4 ≤ k) (hm : k < 2000) :
    2*k*(k+1:ℝ)+k*extra k ≤ L.pre k := by
  have hs : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  by_cases ha : k = 4
  · subst k
    have ht := h.basic 4
    have hh : cost L ρ 4 ≤ ρ*4*(3*4-1)/6 := by simp [cost]
    norm_num [extra] at ht ⊢
    linarith only [ht,hh,h.range.2,
      show 7.8 ≤ √(61:ℝ) from Real.le_sqrt_of_sq_le (by norm_num)]
  by_cases ha' : k = 5
  · subst k
    have hh := h.small_bound 5 (by decide) (by decide)
    norm_num [extra] at hh ⊢
    linarith only [hh]
  have helper (a : ℝ) (ha : claim L k a) (hu : extra k ≤ a*√(k:ℝ)) :
      2*k*(k+1:ℝ)+k*extra k ≤ L.pre k := by
    unfold claim at ha
    linarith only [ha,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) k)]
  by_cases h₁ : k < 100
  · apply helper 0.15 (h.modest (by omega))
    have ht : (k:ℝ) < 100 := by exact_mod_cast h₁
    have hl : 2 ≤ √(k:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hu : √(k:ℝ) ≤ 10 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    unfold extra
    linarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k),hl,hu,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  by_cases h₂ : k < 1000
  · apply helper 0.46 (h.hundreds (by omega))
    have ht : (k:ℝ) < 1000 := by exact_mod_cast h₂
    have ht' : 100 ≤ (k:ℝ) := by exact_mod_cast not_lt.mp h₁
    have hl : 10 ≤ √(k:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hu : √(k:ℝ) ≤ 32 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    unfold extra
    linarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k),hl,hu,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  apply helper 0.63 (h.thousands (by omega))
  have ht : (k:ℝ) < 2000 := by exact_mod_cast hm
  have ht' : 1000 ≤ (k:ℝ) := by exact_mod_cast not_lt.mp h₂
  have hl : 31 ≤ √(k:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hu : √(k:ℝ) ≤ 44.8 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  unfold extra
  linarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k),hl,hu,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

end Control

end FlatContainers.Phase.Wide

