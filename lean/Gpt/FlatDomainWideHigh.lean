import Gpt.FlatDomainWideRate

/-!
Comparison in the upper range. The signed cap test is parameterized
by the two error bounds and their common breakpoint.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real

variable {L : Ladder} {D : ℝ → ℝ} {ρ E x t s : ℝ} {k : ℕ}

open Set (Icc)
open Ladder

lemma check_power {s : ℝ} (hs : 0.97 ≤ s) :
    187.35 * (227/3747 : ℝ)^s < 12.35 := by
  have ha : 0 < (227/3747 : ℝ) := by norm_num
  have hh : (227/3747 : ℝ) ^ (0.97:ℝ) < 12.35/187.35 := by
    by_contra! h
    have H := pow_le_pow_left₀ (by norm_num) h 100
    rw [← Real.rpow_mul_natCast ha.le,
      show (0.97:ℝ)*(↑(100:ℕ):ℝ) = (↑(97:ℕ):ℝ) by norm_num,Real.rpow_natCast] at H
    norm_num at H
  have hl := (Real.rpow_le_rpow_of_exponent_ge ha (by norm_num) hs).trans_lt hh
  linarith only [hl]

theorem transfer_caps {L Q : Ladder} {E s J A B h : ℝ} (he : 0 < E)
    (hj : J = Q.mean E-L.mean E) (hp : 0 < J)
    (hd : ∀ t : ℝ, 0 ≤ t → t ≤ E → Q.mean t - L.mean t ≤ A * t * (J/E))
    (hn : ∀ t : ℝ, 0 ≤ t → t < E → (L.n t:ℝ)-Q.n t ≤ B * (J/E))
    (hs : 0 < s) (hs' : s ≤ 1) (hh : h ∈ Icc 0 1)
    (ht : (A+B)*h = A-1) (hz : (A+B)*h^s < A) :
    L.moment s E < Q.moment s E := by
  let d := J/E
  have hd0 : 0 < d := div_pos hp he
  have hde : d*E = J := div_mul_cancel₀ _ he.ne'
  let r := h*E
  have hr : r ∈ Icc 0 E := ⟨mul_nonneg hh.1 he.le,mul_le_of_le_one_left he.le hh.2⟩
  have hec : (A+B)*d*r = (A-1)*J := by
    unfold r
    rw [← ht,← hde]
    ring
  let D := Q.eval E - L.eval E + ((A+B)*d) • spike r - (A*d) • spike E
  have hf : FiniteAt D E :=
    (((Q.finite E).sub (L.finite E)).add ((spike_finite hr).smul _)).sub
      ((spike_finite ⟨he.le,le_rfl⟩).smul _)
  have heq (f : ℝ → ℝ) : D f = Q.eval E f-L.eval E f+(A+B)*d*f r-A*d*f E := rfl
  have hc : Cuts D E := by
    intro c h
    rw [heq,min_eq_right h.2]
    rcases le_total c r with hcr|hcr
    · rw [min_eq_right hcr]
      have hcap : -(B*d)*c ≤ Q.eval E (fun x => min x c)-L.eval E (fun x => min x c) :=
        cap_error hn h
      linarith only [hcap]
    rw [min_eq_left hcr,Q.cap h.1,L.cap h.1]
    have h₀ : Q.mean (E-c)-L.mean (E-c) ≤ A*(E-c)*d :=
      hd _ (sub_nonneg.mpr h.2) (sub_le_self E h.1)
    linarith only [h₀,hj,hde,hec,congrArg (A*·) hde]
  have hid : D id = 0 := by
    rw [heq,Q.eval_id,L.eval_id,id_eq,id_eq]
    linarith only [hj,hde,hec,congrArg (A*·) hde]
  obtain ⟨m,_,hm⟩ := hf.cap_pos hc he.le (show 0 < s by linarith) hs'
  rw [hid,mul_zero,heq] at hm
  change 0 ≤ Q.moment s E - L.moment s E + (A+B)*d*r^s - A*d*E^s at hm
  unfold r at hm
  rw [Real.mul_rpow hh.1 he.le] at hm
  linarith only [hm,mul_lt_mul_of_pos_right hz (mul_pos hd0 (Real.rpow_pos_of_pos he s))]

namespace Big
variable (h : Big L E) (b : Control L D ρ)
include h b

lemma compare (ht : 0 ≤ t) (ht' : t ≤ E) :
    L.loss t ≤ 12.35*t*(L.excess E/E) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [loss,mean_zero]
  have hh : D E/E ≤ 1.764*(L.excess E/E) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.d_bound b) h.pos.le
  linarith only [b.back t ht,b.scale E t ht ht',mul_le_mul_of_nonneg_left hh ht.le,
    mul_nonneg ht.le (div_nonneg h.gain.le h.pos.le)]

lemma count (g : Stock L) (ht : 0 ≤ t) (ht' : t < E) :
    (L.n t:ℝ)-weyl.n t ≤ 175*(L.excess E/E) := by
  let J := L.excess E
  let r := J/E
  have he := h.pos
  have hr : 7 ≤ r := (le_div_iff₀ he).mpr (by unfold J; linarith only [h.major])
  have hs : √E ≤ 16*r := by
    unfold r J
    rw [← mul_div_assoc,le_div_iff₀ he]
    linarith only [h.growth]
  have hu : D (up ρ E)/up ρ E ≤ 1.95*r := by
    unfold r J
    rw [← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg (by norm_num) h.gain.le) (h.raised g b)
      he (h.shift b).1
  change _ ≤ 175*r
  linarith only [b.more E t ht ht',(weyl_n ht).2,hu,(h.shift b).2,hr,hs]

lemma order (g : Stock L) (hs : 0.97 ≤ s) (hs' : s ≤ 1) :
    L.moment s E < weyl.moment s E := by
  refine transfer_caps (h:=227/3747) (A:=12.35) (B:=175) h.pos (J:=L.excess E)
    rfl h.gain ?_ (fun _ => h.count b g) (by linarith) hs'
    ⟨by norm_num,by norm_num⟩ (by norm_num) ?_
  · intro u hu hu'
    have hh := h.compare b hu hu'
    rw [excess_identity] at hh
    change L.excess u ≤ _
    linarith only [hh,(weyl_loss hu).1]
  · rw [show (12.35:ℝ)+175 = 187.35 by norm_num]
    exact check_power hs

end Big


end FlatContainers.Phase.Wide

