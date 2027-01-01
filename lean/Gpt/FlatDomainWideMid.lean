import Gpt.FlatDomainWideEntropy
import Gpt.FlatDomainPhaseCubic

/-!
Comparison at moderate energies. The exact entropy coefficient reduces
the required surplus in the prefix sum.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real Finset

lemma lift_entropy {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    t + (1-s)*negMulLog t ≤ t ^ s := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [Real.zero_rpow hs.ne']
  have hi := Real.add_one_le_exp (Real.log t*(s-1))
  have heq : t^s = t * Real.exp (Real.log t*(s-1)) := by
    rw [Real.rpow_def_of_pos ht,show Real.log t*s=Real.log t+Real.log t*(s-1) by ring,
      Real.exp_add,Real.exp_log ht]
  rw [heq,negMulLog_def]
  linarith only [mul_le_mul_of_nonneg_left hi ht.le]

lemma lift_scaled {t s E : ℝ} (ht : 0 ≤ t) (he : 0 < E)
    (hs : 0 < s) :
    E^s*(t+(1-s)*E*negMulLog (t/E)) ≤ E*t^s := by
  have hh := lift_entropy (div_nonneg ht he.le) hs
  rw [Real.div_rpow ht he.le,le_div_iff₀ (Real.rpow_pos_of_pos he _)] at hh
  have hb := mul_le_mul_of_nonneg_left hh he.le
  rwa [show E*((t/E+(1-s)*negMulLog (t/E))*E^s) =
    E^s*(t+(1-s)*E*negMulLog (t/E)) by field_simp] at hb

lemma correction {E : ℝ} (he : 4 ≤ E) :
    E/16-3/8 ≤
      ∑ i ∈ range (weyl.n E), negMulLog (weyl.gap E i/E) := by
  have hp : 0 < E := by linarith
  have hx : 0 < E/4 := by positivity
  have hh : ∀ i ∈ range (weyl.n E),
      negMulLog (weyl.gap E i/E) = negMulLog (1-((i:ℝ)+1)/(E/4)) := by
    intro i _
    unfold Ladder.gap
    rw [weyl_z]
    congr 1
    field_simp
  rw [sum_congr rfl hh]
  rw [show E/16=E/4/4 by ring]
  exact rectangles hx _ (weyl_n hp.le).1 (weyl_n hp.le).2.le

lemma lower_sum {E s : ℝ} (he : 4 ≤ E) (hs : 0 < s) (hs' : s ≤ 1) :
    E^s*(weyl.mean E+(1-s)*E*(E/16-3/8)) ≤ E*weyl.moment s E := by
  have hp : 0 < E := by linarith
  have hh (i : ℕ) (hi : i ∈ range (weyl.n E)) :=
    lift_scaled (weyl.gap_mem (mem_range.mp hi)).1 hp hs
  have ht := sum_le_sum hh
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← Ladder.bill_sum] at ht
  have ht' : 0 ≤ (1-s)*E := mul_nonneg (sub_nonneg.mpr hs') hp.le
  refine le_trans ?_ ht
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (correction he) ht') _) (Real.rpow_nonneg hp.le s)

lemma surplus {k d y A : ℝ} (hk : 1 ≤ k) (hd : 0 ≤ d) (hd' : d ≤ 0.03)
    (ha : 0 ≤ A) (ha' : y ≤ 0 → y^2/8 ≤ A) :
    0 < A + (1-0.295*d)*k*(0.014*k+0.09) +
      d*(-0.454*k^2-2.09*k + (0.284*k-3/8)*y + y^2/16) := by
  have hk₀ : 0 ≤ k := by linarith
  have h₀ : 0.99*k*(0.014*k+0.09) ≤ (1-0.295*d)*k*(0.014*k+0.09) := by
    gcongr
    linarith
  have hh : -(0.162*(d*k)^2)-9*d/16 ≤ A+d*((0.284*k-3/8)*y+y^2/16) := by
    rcases le_total y 0 with hy|hy
    · have h₁ : 0 ≤ d*(-3*y/8+y^2/16) := mul_nonneg hd (by nlinarith)
      linarith only [ha' hy,h₁,hd,sq_nonneg (y+1.136*d*k),sq_nonneg (d*k)]
    · have h₁ : -9/16 ≤ -3*y/8+y^2/16 := by nlinarith only [sq_nonneg (y-3)]
      have h₂ : 0 ≤ d*k*y := by positivity
      linarith only [ha,mul_le_mul_of_nonneg_left h₁ hd,h₂,sq_nonneg (d*k)]
  have hw := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hd' hk₀) 2
  have hv := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ 0.454*k^2+2.09*k)
  linarith only [h₀,hh,hw,hv,hd',hk,sq_nonneg k]

lemma wide_gate {E k M d : ℝ} (he : 0 ≤ E) (hk : 1 ≤ k) (hd : 0 ≤ d)
    (hd' : d ≤ 0.03) (hm : M ≤ k*E-2*k*(k+1)-k*(0.014*k+0.09))
    (hw : k*E-2*k*(k+1) ≤ weyl.mean E) :
    (1-0.295*d)*M+0.511*d*E*k < weyl.mean E+d*E*(E/16-3/8) := by
  have hg := surplus (y:=E-4*k) hk hd hd' (sub_nonneg.mpr hw) (by
    intro ht
    have hh := (weyl_loss he).2
    unfold Ladder.loss at hh
    linarith only [hh,ht])
  have hs : 0 ≤ 1-0.295*d := by linarith
  linarith only [hg,mul_le_mul_of_nonneg_left hm hs]

theorem moderate {L : Ladder} {E s : ℝ} (he : 4 ≤ E)
    (hs : 0.97 ≤ s) (hs' : s ≤ 1) (hk : 1 ≤ L.n E)
    (ha : 2*L.n E*(L.n E+1:ℝ)+L.n E*(0.014*L.n E+0.09) ≤ L.pre (L.n E)) :
    L.moment s E < weyl.moment s E := by
  have hp : 0 < E := by linarith
  have ht := L.upper_tangent hp hs hs'
  have hu := lower_sum he (by linarith : 0 < s) hs'
  have hm : L.mean E ≤ L.n E*E-2*L.n E*(L.n E+1:ℝ)-L.n E*(0.014*L.n E+0.09) := by
    rw [Ladder.mean,Ladder.bill]
    linarith only [ha]
  have hv := wide_gate hp.le (by exact_mod_cast hk : 1 ≤ (L.n E:ℝ))
    (sub_nonneg.mpr hs') (by linarith) hm (weyl_best _ _)
  apply (mul_lt_mul_iff_right₀ hp).mp
  exact ht.trans_lt ((mul_lt_mul_of_pos_left hv (Real.rpow_pos_of_pos hp s)).trans_le hu)

end FlatContainers.Phase.Wide

