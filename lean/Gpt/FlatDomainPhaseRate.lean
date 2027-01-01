import Gpt.FlatDomainPhaseFraction
import Gpt.FlatDomainPhaseBlocks

/-!
Numerical transfer from a common energy deficit to the lower envelope of a
family of spectra. We allow a cost of rho*k in the second moment term. This
slack permits a finite antipodal phase argument in place of integration.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset

def up (ρ E : ℝ) := (√E + √ρ)^2

structure Bridge (L : Ladder) (D : ℝ → ℝ) (ρ : ℝ) : Prop where
  range : 0 ≤ ρ ∧ ρ ≤ 1/20
  forward : ∀ E : ℝ, 0 < E → ∀ k : ℕ,
    D E ≤ E^2/8-k*E+L.pre k+√(ρ*k*L.pre k)+ρ*k
  back : ∀ E : ℝ, 0 < E → L.loss E ≤ D E
  lower : ∀ E : ℝ, 0 < E → E^2/(4*(1+√(1+3*E))) ≤ D E
  scale : ∀ E t : ℝ, 0 < t → t ≤ E → D t ≤ 7*t*(D E/E)
  less : ∀ E : ℝ, 0 < E → E/4-L.n E ≤ 64*(D E/E)
  more : ∀ E t : ℝ, 0 ≤ t → t < E →
    (L.n t:ℝ) ≤ t/4+(up ρ E-E)/4+88*(D (up ρ E)/up ρ E)

namespace Ladder
variable {L : Ladder} {E : ℝ}

def excess (L : Ladder) (E : ℝ) := weyl.mean E - L.mean E

lemma excess_identity (L : Ladder) (E : ℝ) :
    L.loss E = L.excess E + weyl.loss E := by
  unfold loss excess
  ring

lemma square (L : Ladder) (E : ℝ) (h : 2*L.n E*(L.n E+1:ℝ) ≤ L.pre (L.n E)) :
    2*(E/4-L.n E)^2 ≤ L.loss E := by
  rw [loss,mean,bill]
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (L.n E)]

lemma excess_pre (L : Ladder) (E : ℝ) :
    L.pre (L.n E) ≤ L.excess E + 2*L.n E*(L.n E+1:ℝ) := by
  change L.pre (L.n E) ≤ weyl.mean E - (L.n E*E-L.pre (L.n E)) + 2*L.n E*(L.n E+1:ℝ)
  linarith only [weyl_best E (L.n E)]

structure Base (L : Ladder) : Prop where
  all : ∀ k : ℕ, 2*k*(k+1:ℝ) ≤ L.pre k
  big : ∀ k : ℕ, 1000 ≤ k → 2*k*(k+1:ℝ)+0.70*k*√(k:ℝ) ≤ L.pre k

lemma Base.first (h : Base L) : L.GlobalFirst := by
  intro E _
  rw [Ladder.mean,Ladder.bill]
  linarith only [h.all (L.n E),weyl_best E (L.n E)]

structure Large (L : Ladder) (E : ℝ) : Prop where
  high : 2000 ≤ E
  power : 0.70*L.n E*√(L.n E:ℝ) ≤ L.excess E
  linear : 22*L.n E ≤ L.excess E
  major : 4*E ≤ L.excess E
  growth : E * √E / 16 ≤ L.excess E

lemma Base.large (h : Base L) (he : 8000 ≤ E ∨ 1000 ≤ L.n E) : Large L E := by
  let k := (L.n E:ℝ)
  let J := L.excess E
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hhi : 2000 ≤ E := by
    rcases he with he|he
    · linarith
    have hh : 1000 ≤ k := by unfold k; exact_mod_cast he
    have hb : 2*k*(k+1) ≤ k*E := (h.all _).trans (L.pre_le le_rfl)
    nlinarith
  have hpos : 0 < E := by linarith
  have far (hf : 5*k ≤ E) : 4*E ≤ J ∧ E*√E/16 ≤ J := by
    have hs : 2*(E/4-k)^2 ≤ L.loss E := L.square _ (h.all _)
    rw [excess_identity] at hs
    have hm : E^2/400 ≤ J := by
      have hh := pow_le_pow_left₀ (show 0 ≤ E/20 by positivity)
        (show E/20 ≤ E/4-k by linarith) 2
      unfold J
      linarith only [hs,(weyl_loss hpos.le).2,hh,mul_le_mul_of_nonneg_right hhi hpos.le,hpos]
    have h₀ : 25 ≤ √E := Real.le_sqrt_of_sq_le (by linarith)
    have h₁ : 25*√E ≤ E := by nlinarith only [h₀,Real.sq_sqrt hpos.le]
    constructor
    · nlinarith
    · linarith only [hm,mul_le_mul_of_nonneg_left h₁ hpos.le]
  by_cases hₖ : 1000 ≤ L.n E
  · have hh : 1000 ≤ k := by unfold k; exact_mod_cast hₖ
    have hb : 0.70*k*√k ≤ J := by
      have ha := L.excess_pre E
      unfold J k
      linarith only [ha,h.big _ hₖ]
    have ht : 22*k ≤ J := by
      have ht' : 31.5 ≤ √k := Real.le_sqrt_of_sq_le (by linarith)
      linarith only [hb,mul_le_mul_of_nonneg_left ht' hk,hk]
    suffices h : 4*E ≤ J ∧ E*√E/16 ≤ J from ⟨hhi,hb,ht,h.1,h.2⟩
    rcases le_total (5*k) E with h'|h'
    · exact far h'
    have h₀ : √E ≤ 2.24*√k := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hk]
      linarith
    have hmult := mul_le_mul h' h₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 5*k)
    exact ⟨by linarith,by linarith only [hb,hmult]⟩
  have hk' : k ≤ 1000 := by
    unfold k
    exact_mod_cast (show L.n E ≤ 1000 by omega)
  have he' : 8000 ≤ E := he.resolve_right hₖ
  obtain ⟨hm,hg⟩ := far (by linarith)
  have hs : √k ≤ 32 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hlin : 22*k ≤ J := by linarith
  have hh : 0.70*k*√k ≤ J := by
    linarith only [mul_le_mul_of_nonneg_left hs hk,hm,hk',he']
  exact ⟨hhi,hh,hlin,hm,hg⟩

namespace Large
variable {D : ℝ → ℝ} {ρ : ℝ}

lemma pos (h : L.Large E) : 0 < E := by linarith only [h.high]

lemma gain (h : L.Large E) : 0 < L.excess E := by linarith only [h.high,h.major]

lemma loss_bound (h : L.Large E) : L.loss E ≤ 1.125 * L.excess E := by
  rw [excess_identity]
  linarith only [h.major,(weyl_loss h.pos.le).2]

lemma fee (h : L.Large E) (b : Bridge L D ρ) :
    √(ρ*L.n E*L.pre (L.n E))+ρ*L.n E ≤ 0.475 * L.excess E := by
  let k := (L.n E:ℝ)
  let J := L.excess E
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hj : 0 < J := h.gain
  have ht : 22*k ≤ J := h.linear
  have hu : 0.70*k*√k ≤ J := h.power
  have h₁ := pow_le_pow_left₀ (by positivity) ht 2
  have h₂ := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,Real.sq_sqrt hk] at h₂
  have h₃ := mul_le_mul_of_nonneg_right ht hj.le
  have h₄ : ρ*k*L.pre (L.n E) ≤ 1/20*k*(J+2*k*(k+1)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right b.range.2 hk) (L.excess_pre E) (L.pre_pos _) (by positivity)
  have h₅ : √(ρ*k*L.pre (L.n E)) ≤ 0.47 * J := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [h₁,h₂,h₃,h₄,sq_nonneg J]
  change √(ρ*k*L.pre (L.n E))+ρ*k ≤ 0.475*J
  linarith only [h₅,mul_le_mul_of_nonneg_right b.range.2 hk,ht,hj]

lemma d_bound (h : L.Large E) (b : Bridge L D ρ) :
    D E ≤ 1.6*L.excess E := by
  have ht := h.loss_bound
  rw [loss,mean,bill] at ht
  linarith only [ht,h.fee b,b.forward E h.pos (L.n E)]

lemma shift (h : L.Large E) (b : Bridge L D ρ) :
    E ≤ up ρ E ∧ up ρ E-E ≤ 0.45*√E := by
  have h₀ : √ρ ≤ 0.224 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [b.range.2]⟩
  have h₁ : 25 ≤ √E := Real.le_sqrt_of_sq_le (by linarith only [h.high])
  unfold up
  constructor
  · nlinarith only [Real.sq_sqrt h.pos.le,Real.sqrt_nonneg E,Real.sqrt_nonneg ρ]
  · linarith only [Real.sq_sqrt h.pos.le,Real.sq_sqrt b.range.1,
      mul_le_mul_of_nonneg_left h₀ (Real.sqrt_nonneg E),h₁,b.range.2]

lemma raised (h : L.Large E) (g : Base L) (b : Bridge L D ρ) :
    D (up ρ E) ≤ 1.78*L.excess E := by
  let t := up ρ E
  let J := L.excess E
  let k := (L.n E:ℝ)
  have hj : 0 < J := h.gain
  have ht : E ≤ t := (h.shift b).1
  have hs : t-E ≤ 0.45*√E := (h.shift b).2
  have hd : t-E ≤ 0.225*√J := by
    have hf : √E ≤ 0.5*√J := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hj.le]
      unfold J
      linarith only [h.major]
    linarith only [hs,hf]
  have hw : E/4-k ≤ 0.75*√J := by
    have hf : 2*(E/4-k)^2 ≤ 1.125*J := (L.square _ (g.all _)).trans h.loss_bound
    nlinarith only [Real.sq_sqrt hj.le,Real.sqrt_nonneg J,hf]
  have hu : (E/4-k)*(t-E) ≤ (0.75*√J)*(0.225*√J) :=
    mul_le_mul hw hd (sub_nonneg.mpr ht) (by positivity)
  have hv := pow_le_pow_left₀ (sub_nonneg.mpr ht) hd 2
  have hw' : E^2/8-(k*E-L.pre (L.n E)) ≤ 1.125*J := h.loss_bound
  have hh : D t ≤ t^2/8-k*t+L.pre (L.n E)+0.475*J := by
    have hH := b.forward t (h.pos.trans_le ht) (L.n E)
    unfold J k
    linarith only [hH,h.fee b]
  change D t ≤ 1.78*J
  linarith only [hu,hv,hh,hw',Real.sq_sqrt hj.le,hj]

end Large
end Ladder
end FlatContainers.Phase

