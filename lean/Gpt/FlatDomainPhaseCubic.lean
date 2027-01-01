import Gpt.FlatDomainPhaseEntropy

/-!
The Weyl ladder contributes the cubic moment needed by the small-rank
comparison. This uses a polynomial summation identity, including the
fractional part of the test energy.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset

def cubic (m x : ℝ) :=
  8*x^2*m*(m+1)-2*x*m*(m+1)*(2*m+1)-m^2*(m+1)^2

lemma entropy_sum {x : ℝ} (hx : 0 < x) (m : ℕ) :
    16*x^3*(∑ i ∈ range m, entropy (1-((i:ℝ)+1)/x)) = cubic m x := by
  induction m with
  | zero => simp [cubic]
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold entropy cubic
    field_simp
    ring

lemma cubic_bound {m x : ℝ} (hm : 1 ≤ m) (hm' : m ≤ x) (hx : x ≤ m+1) :
    16*x^3*(3*x/16-1/4) ≤ cubic m x := by
  let v := x-m
  have hv : 0 ≤ v := sub_nonneg.mpr hm'
  have hv' : v ≤ 1 := by unfold v; linarith
  have hm₀ : 0 ≤ m := by linarith
  have h₁ : 0 ≤ m^2*(4*m-3) := mul_nonneg (sq_nonneg _) (by linarith)
  have h₂ : 0 ≤ v*m*(m*(22-10*v)-2) :=
    mul_nonneg (by positivity) (by nlinarith)
  have h₃ : 0 ≤ m*v^2*(20-12*v) := mul_nonneg (by positivity) (by linarith)
  have h₄ : 0 ≤ v^3*(4-3*v) := mul_nonneg (by positivity) (by linarith)
  have he : x = m+v := by unfold v; ring
  rw [he]
  unfold cubic
  linarith only [h₁,h₂,h₃,h₄]

lemma weyl_entropy {E : ℝ} (he : 4 ≤ E) :
    3*(E/4)/16-1/4 ≤
      ∑ i ∈ range (weyl.n E), entropy (weyl.gap E i/E) := by
  have hp : 0 < E := by linarith
  have hx : 0 < E/4 := by positivity
  have hh : ∀ i ∈ range (weyl.n E),
      entropy (weyl.gap E i/E) = entropy (1-((i:ℝ)+1)/(E/4)) := by
    intro i _
    unfold Ladder.gap
    rw [weyl_z]
    congr 1
    field_simp
  rw [sum_congr rfl hh]
  apply (mul_le_mul_iff_right₀ (show 0 < 16*(E/4)^3 by positivity)).mp
  rw [entropy_sum hx]
  have ht := weyl_n hp.le
  have hm : 1 ≤ weyl.n E := by
    apply weyl.lt_n.mpr
    simpa [weyl_z] using he
  exact cubic_bound (by exact_mod_cast hm) ht.1 ht.2.le

lemma weyl_floor {E s : ℝ} (he : 4 ≤ E) (hs : 0 < s) (hs' : s ≤ 1) :
    E^s*(weyl.mean E+(1-s)*E*(3*(E/4)/16-1/4)) ≤ E*weyl.moment s E := by
  have hp : 0 < E := by linarith
  have hh (i : ℕ) (hi : i ∈ range (weyl.n E)) :=
    entropy_scaled (weyl.gap_mem (mem_range.mp hi)).1 (weyl.gap_mem (mem_range.mp hi)).2 hp hs hs'
  have ht := sum_le_sum hh
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← Ladder.bill_sum] at ht
  have ht' : 0 ≤ (1-s)*E := mul_nonneg (sub_nonneg.mpr hs') hp.le
  refine le_trans ?_ ht
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (weyl_entropy he) ht') _) (Real.rpow_nonneg hp.le s)

namespace Ladder
variable {L : Ladder} {E s : ℝ}

lemma upper_tangent (L : Ladder) (he : 0 < E) (hs : 0.97 ≤ s) (hs' : s ≤ 1) :
    E*L.moment s E ≤ E^s*((1-0.295*(1-s))*L.mean E + 0.511*(1-s)*E*L.n E) := by
  have hh (i : ℕ) (hi : i ∈ range (L.n E)) :=
    tangent_scaled (L.gap_mem (mem_range.mp hi)).1 he hs hs'
  have ht := sum_le_sum hh
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← Ladder.bill_sum,sum_const,card_range,
    nsmul_eq_mul,mul_comm (L.n E:ℝ)] at ht
  exact ht

end Ladder
end FlatContainers.Phase

