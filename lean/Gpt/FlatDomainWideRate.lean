import Gpt.FlatDomainWideBase

/-!
Large active rank or high absolute energy. A common statement treats
both regimes and supplies the estimates for the record argument as well.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real Finset

variable {L : Ladder} {D : ℝ → ℝ} {ρ E x t s : ℝ} {k : ℕ}

open Ladder

structure Big (L : Ladder) (E : ℝ) : Prop where
  high : 4000 ≤ E
  power : 0.65*L.n E*√(L.n E:ℝ) ≤ L.excess E
  linear : 29*L.n E ≤ L.excess E
  major : 7*E ≤ L.excess E
  growth : E*√E/16 ≤ L.excess E

lemma Stock.big_at (h : Stock L) (he : 16000 ≤ E ∨ 2000 ≤ L.n E) : Big L E := by
  let k := (L.n E:ℝ)
  let J := L.excess E
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hhi : 4000 ≤ E := by
    rcases he with he|he
    · linarith
    have hh : 2000 ≤ k := by unfold k; exact_mod_cast he
    have hb : 2*k*(k+1) ≤ k*E := (h.all _).trans (L.pre_le le_rfl)
    nlinarith
  have hpos : 0 < E := by linarith
  have far (hf : 4.5*k ≤ E) : E^2/800 ≤ J ∧ E*√E/16 ≤ J := by
    have hs : 2*(E/4-k)^2 ≤ L.loss E := L.square _ (h.all _)
    rw [excess_identity] at hs
    have hm : E^2/800 ≤ J := by
      have hh := pow_le_pow_left₀ (show 0 ≤ E/36 by positivity)
        (show E/36 ≤ E/4-k by linarith) 2
      unfold J
      linarith only [hs,(weyl_loss hpos.le).2,hh,mul_le_mul_of_nonneg_right hhi hpos.le,hpos]
    have h₀ : 50 ≤ √E := Real.le_sqrt_of_sq_le (by linarith)
    have h₁ : 50*√E ≤ E := by nlinarith only [h₀,Real.sq_sqrt hpos.le]
    exact ⟨hm,by linarith only [hm,mul_le_mul_of_nonneg_left h₁ hpos.le]⟩
  by_cases hₖ : 2000 ≤ L.n E
  · have hh : 2000 ≤ k := by unfold k; exact_mod_cast hₖ
    have hb : 0.65*k*√k ≤ J := by
      have ha := L.excess_pre E
      have hw := h.big _ hₖ
      unfold claim at hw
      unfold J k
      linarith only [ha,hw]
    have ht : 29*k ≤ J := by
      have ht' : 44.7 ≤ √k := Real.le_sqrt_of_sq_le (by linarith)
      linarith only [hb,mul_le_mul_of_nonneg_left ht' hk,hk]
    have hu : 7*E ≤ J := by
      have hw := h.big _ hₖ
      unfold claim at hw
      have hi := (weyl_loss hpos.le).2
      have ht' : 44.7 ≤ √k := Real.le_sqrt_of_sq_le (by linarith)
      have hs := mul_le_mul_of_nonneg_left ht' hk
      have hd := sq_nonneg (E-4*k-30)
      unfold J
      unfold loss at hi
      unfold k at hh hs hd hk
      rw [excess,show L.mean E = L.n E*E-L.pre (L.n E) from rfl]
      linarith only [hh,hs,hd,hi,hw,hk]
    refine ⟨hhi,hb,ht,hu,?_⟩
    rcases le_total (4.5*k) E with h'|h'
    · exact (far h').2
    have h₀ : √E ≤ 2.13*√k := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hk]
      linarith
    have hmult := mul_le_mul h' h₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 4.5*k)
    change E*√E/16 ≤ J
    linarith only [hb,hmult,mul_nonneg hk (Real.sqrt_nonneg k)]
  have hk' : k ≤ 2000 := by
    unfold k
    exact_mod_cast (show L.n E ≤ 2000 by omega)
  have he' : 16000 ≤ E := he.resolve_right hₖ
  obtain ⟨hm,hg⟩ := far (by linarith)
  have hs : √k ≤ 45 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hi : 7*E ≤ J := by linarith only [hm,mul_le_mul_of_nonneg_left he' hpos.le,hpos]
  have hlin : 29*k ≤ J := by linarith
  have hh : 0.65*k*√k ≤ J := by
    linarith only [mul_le_mul_of_nonneg_left hs hk,hi,hk',he']
  exact ⟨hhi,hh,hlin,hi,hg⟩

namespace Big
lemma pos (h : Big L E) : 0 < E := by linarith only [h.high]

lemma gain (h : Big L E) : 0 < L.excess E := by linarith only [h.high,h.major]

lemma loss_bound (h : Big L E) : L.loss E ≤ 1.0715 * L.excess E := by
  rw [excess_identity]
  linarith only [h.major,h.gain,(weyl_loss h.pos.le).2]

lemma fee (h : Big L E) (b : Control L D ρ) :
    √(ρ*L.n E*L.pre (L.n E))+ρ*L.n E/3 ≤ 0.692 * L.excess E := by
  let k := (L.n E:ℝ)
  let J := L.excess E
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hj : 0 < J := h.gain
  have ht : 29*k ≤ J := h.linear
  have hu : 0.65*k*√k ≤ J := h.power
  have h₁ := pow_le_pow_left₀ (by positivity) ht 2
  have h₂ := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,Real.sq_sqrt hk] at h₂
  have h₃ := mul_le_mul_of_nonneg_right ht hj.le
  have h₄ : ρ*k*L.pre (L.n E) ≤ 1/10*k*(J+2*k*(k+1)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right b.range.2 hk) (L.excess_pre E) (L.pre_pos _) (by positivity)
  have h₅ : √(ρ*k*L.pre (L.n E)) ≤ 0.6908 * J := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [h₁,h₂,h₃,h₄,sq_nonneg J]
  change √(ρ*k*L.pre (L.n E))+ρ*k/3 ≤ 0.692*J
  linarith only [h₅,mul_le_mul_of_nonneg_right b.range.2 hk,ht,hj]

lemma cost_bound (h : Big L E) (b : Control L D ρ) :
    cost L ρ (L.n E) ≤ 0.692 * L.excess E :=
  (min_le_right _ _).trans (h.fee b)

lemma d_bound (h : Big L E) (b : Control L D ρ) :
    D E ≤ 1.764*L.excess E := by
  have ht := h.loss_bound
  rw [loss,mean,bill] at ht
  linarith only [ht,h.gain,h.cost_bound b,b.forward E h.pos (L.n E)]

lemma shift (h : Big L E) (b : Control L D ρ) :
    E ≤ up ρ E ∧ up ρ E-E ≤ 0.635*√E := by
  have h₀ : √ρ ≤ 0.3163 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [b.range.2]⟩
  have h₁ : 63 ≤ √E := Real.le_sqrt_of_sq_le (by linarith only [h.high])
  unfold up
  constructor
  · nlinarith only [Real.sq_sqrt h.pos.le,Real.sqrt_nonneg E,Real.sqrt_nonneg ρ]
  · linarith only [Real.sq_sqrt h.pos.le,Real.sq_sqrt b.range.1,
      mul_le_mul_of_nonneg_left h₀ (Real.sqrt_nonneg E),h₁,b.range.2]

lemma raised (h : Big L E) (g : Stock L) (b : Control L D ρ) :
    D (up ρ E) ≤ 1.95*L.excess E := by
  let t := up ρ E
  let J := L.excess E
  let k := (L.n E:ℝ)
  have hj : 0 < J := h.gain
  have ht : E ≤ t := (h.shift b).1
  have hs : t-E ≤ 0.635*√E := (h.shift b).2
  have hd : t-E ≤ 0.241*√J := by
    have hf : √E ≤ 0.379*√J := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hj.le]
      unfold J
      linarith only [h.major,h.gain]
    linarith only [hs,hf,Real.sqrt_nonneg J]
  have hw : E/4-k ≤ 0.733*√J := by
    have hf : 2*(E/4-k)^2 ≤ 1.0715*J := (L.square _ (g.all _)).trans h.loss_bound
    nlinarith only [Real.sq_sqrt hj.le,Real.sqrt_nonneg J,hf]
  have hu : (E/4-k)*(t-E) ≤ (0.733*√J)*(0.241*√J) :=
    mul_le_mul hw hd (sub_nonneg.mpr ht) (by positivity)
  have hv := pow_le_pow_left₀ (sub_nonneg.mpr ht) hd 2
  have hw' : E^2/8-(k*E-L.pre (L.n E)) ≤ 1.0715*J := h.loss_bound
  have hh : D t ≤ t^2/8-k*t+L.pre (L.n E)+0.692*J := by
    have hH := b.forward t (h.pos.trans_le ht) (L.n E)
    unfold J k
    linarith only [hH,h.cost_bound b]
  change D t ≤ 1.95*J
  linarith only [hu,hv,hh,hw',Real.sq_sqrt hj.le,hj]

end Big

end FlatContainers.Phase.Wide

