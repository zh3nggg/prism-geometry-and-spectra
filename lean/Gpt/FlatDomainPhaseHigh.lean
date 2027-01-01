import Gpt.FlatDomainPhaseRate

/-!
Large ranks and real powers. The shift in the count is measured relative
to the energy being counted. The upper argument of the planar deficit
remains fixed across the full interval.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset

namespace Ladder
variable {L : Ladder} {E ρ s t : ℝ} {D : ℝ → ℝ}

namespace Large
variable (h : L.Large E) (b : Bridge L D ρ)
include h b

lemma compare (ht : 0 ≤ t) (ht' : t ≤ E) :
    L.loss t ≤ 11.2*t*(L.excess E/E) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [loss,mean_zero]
  have hh : D E/E ≤ 1.6*(L.excess E/E) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.d_bound b) h.pos.le
  linarith only [b.back t ht,b.scale E t ht ht',mul_le_mul_of_nonneg_left hh ht.le]

lemma count (g : Base L) (ht : 0 ≤ t) (ht' : t < E) :
    (L.n t:ℝ)-weyl.n t ≤ 160*(L.excess E/E) := by
  let J := L.excess E
  let r := J/E
  have he := h.pos
  have hr : 4 ≤ r := (le_div_iff₀ he).mpr (by unfold J; linarith only [h.major])
  have hs : √E ≤ 16*r := by
    unfold r J
    rw [← mul_div_assoc,le_div_iff₀ he]
    linarith only [h.growth]
  have hu : D (up ρ E)/up ρ E ≤ 1.78*r := by
    unfold r J
    rw [← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg (by norm_num) h.gain.le) (h.raised g b)
      he (h.shift b).1
  change _ ≤ 160*r
  linarith only [b.more E t ht ht',(weyl_n ht).2,hu,(h.shift b).2,hr,hs]

lemma order (g : Base L) (hs : 0.97 ≤ s) (hs' : s ≤ 1) :
    L.moment s E < weyl.moment s E := by
  refine fractional h.pos (J:=L.excess E) rfl h.gain ?_ (fun _ => h.count b g) hs hs'
  intro u hu hu'
  have hh := h.compare b hu hu'
  rw [excess_identity] at hh
  change L.excess u ≤ _
  linarith only [hh,(weyl_loss hu).1]

end Large

theorem Base.growth (g : Base L) (b : Bridge L D ρ) : Growth L := by
  have ho {E : ℝ} (he : 8000 ≤ E) := g.large (E:=E) (Or.inl he)
  have hl {E : ℝ} (he : 8000 ≤ E) : L.excess E ≤ L.loss E := by
    rw [excess_identity]
    exact le_add_of_nonneg_right (weyl_loss (ho he).pos.le).1
  constructor
  · intro E he
    exact (ho he).growth.trans (hl he)
  · intro E u he hu hu'
    exact ((ho he).compare b hu hu').trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hl he) (ho he).pos.le) (by positivity))
  · intro E he
    have hh := ho he
    have hu : D E/E ≤ 1.6*(L.loss E/E) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((hh.d_bound b).trans (mul_le_mul_of_nonneg_left (hl he) (by norm_num))) hh.pos.le
    have hp : 0 < L.loss E/E := div_pos (hh.gain.trans_le (hl he)) hh.pos
    linarith only [b.less E hh.pos,hu,hp]

end Ladder
end FlatContainers.Phase

