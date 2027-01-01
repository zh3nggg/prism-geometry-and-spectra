import Gpt.YangDimensionShift
import Gpt.YangDimensionLower

/-!
A finite bound for the energy of any competitor from a single
prefix-sum optimization. The scalar tangent defect is nonnegative
by concavity of t^c for c at most one.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {N : ℕ} {M : ℝ}

def margin (c : ℝ) := 2*(1+c)+1/(2+c)

def major (c M : ℝ) (n : ℕ) :=
  c*(2+c)/(2*(1+c))*M^2*(n+margin c)*(n:ℝ)^c

lemma tangent (hc : 0 < c) (hu : c ≤ 1) (n : ℕ) :
    c*((n:ℝ)+1)^c ≤ (n+1)*(((n:ℝ)+1)^c-(n:ℝ)^c) := by
  have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hh := rpow_one_add_le_one_add_mul_self
    (show (-1:ℝ) ≤ -(1/((n:ℝ)+1)) by rw [neg_le_neg_iff,div_le_one hp]; simp)
    hc.le hu
  have he : (1 + -(1/((n:ℝ)+1)))*((n:ℝ)+1) = n := by
    field_simp
    ring
  have hl := nonneg_of_mul_nonneg_left (he.trans_ge (Nat.cast_nonneg _)) hp
  have hr := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp.le c)
  rw [← Real.mul_rpow hl hp.le,he] at hr
  field_simp at hr
  linarith only [hr]

lemma margin_pos (hc : 0 < c) : 0 < margin c := by unfold margin; positivity

lemma major_step (hc : 0 < c) (hu : c ≤ 1) (n : ℕ) (M : ℝ) :
    c*((2+c)*n+2*(1+c)^2)*M^2*((n:ℝ)+1)^c ≤
      2*(n+1)*(major c M (n+1)-major c M n) := by
  rw [← sub_nonneg]
  have hw := margin_pos hc
  convert! mul_nonneg
    (show 0 ≤ c*(2+c)/(1+c)*M^2*(n+margin c) by positivity)
    (sub_nonneg.mpr (tangent hc hu n)) using 1
  unfold major margin
  push_cast
  field_simp
  ring

lemma bound_sum (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hb : Leader c N b)
    (hn : 0 < n) (hi : n ≤ N) :
    prefixSum a n ≤ n*(readout c b N*((n:ℝ)+1)^(c/2)) ∧
    a n ≤ (1+c)*(readout c b N*((n:ℝ)+1)^(c/2)) := by
  have hh := consequence hc hu ha hn hi hb
  rw [readout,div_le_iff₀ (by positivity)] at hh
  have he : prefixSum a n ≤ n*(readout c b N*((n:ℝ)+1)^(c/2)) := by
    linarith only [hh]
  refine ⟨he,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [mul_left_comm]
  exact (ha.raw.bounds hc n).2.trans (mul_le_mul_of_nonneg_left he (by positivity))

lemma budget (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hb : Leader c N b)
    (hn : 0 < n) (hi : n ≤ N) :
    2*n*energy c a (n+1) - 2*((n:ℝ)+1)*energy c a n ≤
      2*n*(n+1)*(major c (readout c b N) (n+1)-major c (readout c b N) n) := by
  let M := readout c b N
  let v := M*((n:ℝ)+1)^(c/2)
  have he : v^2 = M^2*((n:ℝ)+1)^c := by
    rw [show v = M*((n:ℝ)+1)^(c/2) by rfl,mul_pow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hh : c*(2+c)*(n*v)^2 + 2*c*n*((1+c)*v)^2 =
      n*(c*((2+c)*n+2*(1+c)^2)*M^2*((n:ℝ)+1)^c) := by
    rw [mul_pow,mul_pow (1+c),he]
    ring
  obtain ⟨hl,hr⟩ := bound_sum hc hu ha hb hn hi
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (prefix_pos ha.pos hn).le hl 2)
    (show 0 ≤ c*(2+c) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.pos n).le hr 2)
    (show 0 ≤ 2*c*n by positivity)
  rw [raw_step]
  refine le_trans (b := c*(2+c)*(n*v)^2+2*c*n*((1+c)*v)^2)
    (add_le_add ((sub_le_self _ (sq_nonneg _)).trans h₁) h₂) ?_
  rw [hh]
  convert! mul_le_mul_of_nonneg_left (major_step hc hu n M) (Nat.cast_nonneg (α := ℝ) n) using 1
  unfold M
  ring

lemma major_init (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hb : Leader c N b)
    (hN : 0 < N) : energy c a 1 ≤ major c (readout c b N) 1 := by
  let M := readout c b N
  have he := (bound_sum hc hu ha hb (show 0 < 1 by decide) hN).1
  norm_num [prefixSum,ha.start] at he
  have hh : 1 ≤ 2*M^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) he 2
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at hh
    norm_num at hh
    have hl := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hu
    rw [Real.rpow_one] at hl
    have hr := hh.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg M))
    rwa [mul_comm] at hr
  have hm : 2*(1+c) ≤ margin c := le_add_of_nonneg_right (by positivity)
  have he' : energy c a 1 = c := by simp [energy,prefixSum,ha.start]
  rw [he',major,Nat.cast_one,Real.one_rpow,mul_one]
  change c ≤ c*(2+c)/(2*(1+c))*M^2*(1+margin c)
  have he'' : 1 ≤ (2+c)*M^2 := hh.trans (mul_le_mul_of_nonneg_right
    (by linarith) (sq_nonneg _))
  have hl := mul_le_mul he'' (le_trans hm (le_add_of_nonneg_left zero_le_one))
    (by positivity) (by positivity)
  field_simp
  linarith only [hl]

theorem envelope (hc : 0 < c) (hu : c ≤ 1) (ha : Relaxed c a) (hb : Leader c N b)
    (hn : 0 < n) (hi : n ≤ N) :
    energy c a n ≤ n*major c (readout c b N) n := by
  induction n,hn using Nat.le_induction with
  | base => simpa only [Nat.cast_one,one_mul] using major_init hc hu ha hb hi
  | succ n hn ih =>
    have hh := budget hc hu ha hb hn (Nat.le_of_succ_le hi)
    have ht := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi))
      (show 0 ≤ (n:ℝ)+1 by positivity)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n by positivity)
    rw [Nat.cast_succ]
    linarith only [hh,ht]

end Certificate

end FlatContainers.Yang
end
