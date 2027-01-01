import Gpt.FlatDomainPhaseBook

/-!
Scalar power bounds. A cubic entropy minorant and a tangent at one half
give rational comparisons throughout the interval from 97/100 to 1.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset

def entropy (t : ℝ) := t*(1-t) + t*(1-t)^2/4

lemma entropy_lower {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 < s) (hs' : s ≤ 1) :
    t + (1-s)*entropy t ≤ t ^ s := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [entropy,Real.zero_rpow hs.ne']
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at hh
  have hy : (1-t)^2 ≤ (2*(1-√t))^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr ht')
    nlinarith only [Real.sq_sqrt ht.le,sq_nonneg (1-√t)]
  have he : entropy t ≤ -(t * Real.log t) := by
    have hz : (1-t)+(1-t)^2/4 ≤ -Real.log t := by
      linarith only [hh,hy,Real.sq_sqrt ht.le]
    unfold entropy
    linarith only [mul_le_mul_of_nonneg_left hz ht.le]
  have hi := Real.add_one_le_exp (Real.log t*(s-1))
  have heq : t^s = t * Real.exp (Real.log t*(s-1)) := by
    rw [Real.rpow_def_of_pos ht,show Real.log t*s=Real.log t+Real.log t*(s-1) by ring,
      Real.exp_add,Real.exp_log ht]
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hi ht.le,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs')]

lemma power_two {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.03) :
    (2:ℝ) ^ d ≤ 1 + 0.705*d := by
  have hp : (2:ℝ) ^ (0.03:ℝ) ≤ 1+0.705*0.03 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num) h.le 100
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (0.03:ℝ)*(↑(100:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
    norm_num at hh
  have h := (convexOn_rpow_left (by norm_num : (0:ℝ) < 2)).2
    (Set.mem_univ (0:ℝ)) (Set.mem_univ (0.03:ℝ))
    (show 0 ≤ 1-100*d/3 by linarith) (show 0 ≤ 100*d/3 by positivity) (by ring)
  simp only [smul_eq_mul,Real.rpow_zero] at h
  rw [show (1-100*d/3)*0 + 100*d/3*0.03 = d by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_left hp hd]

lemma tangent {t s : ℝ} (ht : 0 ≤ t) (hs : 0.97 ≤ s) (hs' : s ≤ 1) :
    t ^ s ≤ (1-0.295*(1-s))*t + 0.511*(1-s) := by
  have h₀ : 0 ≤ 1-s := sub_nonneg.mpr hs'
  have h₁ : 0 < s := by linarith
  have h : (2*t)^s ≤ s*(2*t)+(1-s) := by
    rcases ht.eq_or_lt with rfl|ht
    · simp [Real.zero_rpow h₁.ne',h₀]
    have hh := (convexOn_rpow_left (show 0 < 2*t by positivity)).2
      (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ)) h₁.le h₀ (by ring)
    simpa [smul_eq_mul] using hh
  have hp := Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) (1-s)
  have he : (2:ℝ)^(1-s)*(2*t)^s = 2*t^s := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht,← mul_assoc,← Real.rpow_add (by norm_num),
      sub_add_cancel,Real.rpow_one]
  have hu := power_two h₀ (by linarith)
  have hm : (2:ℝ)^(1-s)*s ≤ 1-0.295*(1-s) := by
    linarith only [mul_le_mul_of_nonneg_right hu h₁.le,sq_nonneg (1-s)]
  have hv : (2:ℝ)^(1-s) ≤ 1.022 := by linarith only [hu,hs]
  linarith only [he,mul_le_mul_of_nonneg_left h hp.le,mul_le_mul_of_nonneg_right hm ht,
    mul_le_mul_of_nonneg_right hv h₀]

lemma tangent_scaled {t s E : ℝ} (ht : 0 ≤ t) (he : 0 < E)
    (hs : 0.97 ≤ s) (hs' : s ≤ 1) :
    E * t^s ≤ E^s*((1-0.295*(1-s))*t + 0.511*(1-s)*E) := by
  have hh := tangent (div_nonneg ht he.le) hs hs'
  rw [Real.div_rpow ht he.le,div_le_iff₀ (Real.rpow_pos_of_pos he _)] at hh
  have hb := mul_le_mul_of_nonneg_left hh he.le
  rwa [show E*(((1-0.295*(1-s))*(t/E)+0.511*(1-s))*E^s) =
    E^s*((1-0.295*(1-s))*t + 0.511*(1-s)*E) by field_simp] at hb

lemma entropy_scaled {t s E : ℝ} (ht : 0 ≤ t) (ht' : t ≤ E) (he : 0 < E)
    (hs : 0 < s) (hs' : s ≤ 1) :
    E^s*(t+(1-s)*E*entropy (t/E)) ≤ E*t^s := by
  have hh := entropy_lower (div_nonneg ht he.le) ((div_le_one he).mpr ht') hs hs'
  rw [Real.div_rpow ht he.le,le_div_iff₀ (Real.rpow_pos_of_pos he _)] at hh
  have hb := mul_le_mul_of_nonneg_left hh he.le
  rwa [show E*((t/E+(1-s)*entropy (t/E))*E^s) =
    E^s*(t+(1-s)*E*entropy (t/E)) by field_simp] at hb

end FlatContainers.Phase

