import Gpt.FlatDomainPhasePower

/-!
A quantitative passage below order one. A global bound for the integrated
deficit and a local bound for the excess count give a piecewise linear
comparison with a single break point. The scalar condition on the power
is certified here by exact rational arithmetic.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset
open Set (Icc)

lemma fraction {s : ℝ} (hs : 0.97 ≤ s) :
    171.2 * (51/856 : ℝ)^s < 11.2 := by
  have ha : 0 < (51/856 : ℝ) := by norm_num
  have hh : (51/856 : ℝ) ^ (0.97:ℝ) < 11.2/171.2 := by
    by_contra! h
    have H := pow_le_pow_left₀ (by norm_num) h 100
    rw [← Real.rpow_mul_natCast ha.le,
      show (0.97:ℝ)*(↑(100:ℕ):ℝ) = (↑(97:ℕ):ℝ) by norm_num,Real.rpow_natCast] at H
    norm_num at H
  have hl := (Real.rpow_le_rpow_of_exponent_ge ha (by norm_num) hs).trans_lt hh
  linarith only [hl]

namespace Ladder

theorem fractional {L Q : Ladder} {E s J : ℝ} (he : 0 < E)
    (hj : J = Q.mean E-L.mean E) (hp : 0 < J)
    (hd : ∀ t : ℝ, 0 ≤ t → t ≤ E → Q.mean t - L.mean t ≤ 11.2 * t * (J/E))
    (hn : ∀ t : ℝ, 0 ≤ t → t < E → (L.n t:ℝ)-Q.n t ≤ 160 * (J/E))
    (hs : 0.97 ≤ s) (hs' : s ≤ 1) :
    L.moment s E < Q.moment s E := by
  let d := J/E
  have hd0 : 0 < d := div_pos hp he
  have hde : d*E = J := div_mul_cancel₀ _ he.ne'
  let r := 51/856*E
  have hr : r ∈ Icc 0 E := ⟨by unfold r; positivity,by unfold r; linarith⟩
  let D := Q.eval E - L.eval E + (171.2*d) • spike r - (11.2*d) • spike E
  have hf : FiniteAt D E :=
    (((Q.finite E).sub (L.finite E)).add ((spike_finite hr).smul _)).sub
      ((spike_finite ⟨he.le,le_rfl⟩).smul _)
  have heq (f : ℝ → ℝ) : D f = Q.eval E f-L.eval E f+171.2*d*f r-11.2*d*f E := rfl
  have hc : Cuts D E := by
    intro c h
    rw [heq,min_eq_right h.2]
    rcases le_total c r with hcr|hcr
    · rw [min_eq_right hcr]
      have hcap : -(160*d)*c ≤ Q.eval E (fun x => min x c)-L.eval E (fun x => min x c) :=
        cap_error hn h
      linarith only [hcap]
    rw [min_eq_left hcr,Q.cap h.1,L.cap h.1]
    have h₀ : Q.mean (E-c)-L.mean (E-c) ≤ 11.2*(E-c)*d :=
      hd _ (sub_nonneg.mpr h.2) (sub_le_self E h.1)
    unfold r
    linarith only [h₀,hj,hde]
  have hid : D id = 0 := by
    rw [heq,Q.eval_id,L.eval_id,id_eq,id_eq]
    unfold r
    linarith only [hj,hde]
  obtain ⟨m,_,hm⟩ := hf.cap_pos hc he.le (show 0 < s by linarith) hs'
  rw [hid,mul_zero,heq] at hm
  change 0 ≤ Q.moment s E - L.moment s E + 171.2*d*r^s - 11.2*d*E^s at hm
  unfold r at hm
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 51/856) he.le] at hm
  linarith only [hm,mul_lt_mul_of_pos_right (fraction hs) (mul_pos hd0 (Real.rpow_pos_of_pos he s))]

end Ladder
end FlatContainers.Phase

