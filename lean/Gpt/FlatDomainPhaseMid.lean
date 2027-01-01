import Gpt.FlatDomainPhaseCubic
import Gpt.FlatDomainPhasePrefix

/-!
Comparison at finite ranks. The entire finite prefix can be tested using
only its first power sum and the cubic moment of the discrete Weyl sequence.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset

lemma quadratic {k d y A : ℝ} (hk : 1 ≤ k) (hd : 0 ≤ d) (hd' : d ≤ 0.03)
    (ha : 0 ≤ A) (ha' : y ≤ 0 → y^2/8 ≤ A) :
    0 < A + (1-0.295*d)*k*(0.022*k+0.1) +
      d*(-0.704*k^2-1.59*k + (0.159*k-1/4)*y + 3*y^2/64) := by
  have hk₀ : 0 ≤ k := by linarith
  have h₀ : 0.99*k*(0.022*k+0.1) ≤ (1-0.295*d)*k*(0.022*k+0.1) := by
    gcongr
    linarith
  have hh : -(0.06*(d*k)^2)-d/3 ≤ A+d*((0.159*k-1/4)*y+3*y^2/64) := by
    rcases le_total y 0 with hy|hy
    · have h₁ : 0 ≤ d*(-y/4+3*y^2/64) := mul_nonneg hd (by nlinarith)
      linarith only [ha' hy,h₁,hd,sq_nonneg (y+0.636*d*k),sq_nonneg (d*k)]
    · have h₁ : -1/3 ≤ -y/4+3*y^2/64 := by nlinarith only [sq_nonneg (y-8/3)]
      have h₂ : 0 ≤ d*k*y := by positivity
      linarith only [ha,mul_le_mul_of_nonneg_left h₁ hd,h₂,sq_nonneg (d*k)]
  have hw := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hd' hk₀) 2
  have hv := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ 0.704*k^2+1.59*k)
  linarith only [h₀,hh,hw,hv,hd',hk,sq_nonneg k]

lemma finite_gate {E k M d : ℝ} (he : 0 ≤ E) (hk : 1 ≤ k) (hd : 0 ≤ d)
    (hd' : d ≤ 0.03) (hm : M ≤ k*E-2*k*(k+1)-k*(0.022*k+0.1))
    (hw : k*E-2*k*(k+1) ≤ weyl.mean E) :
    (1-0.295*d)*M+0.511*d*E*k < weyl.mean E+d*E*(3*(E/4)/16-1/4) := by
  have hg := quadratic (y:=E-4*k) hk hd hd' (sub_nonneg.mpr hw) (by
    intro ht
    have hh := (weyl_loss he).2
    unfold Ladder.loss at hh
    linarith only [hh,ht])
  have hs : 0 ≤ 1-0.295*d := by linarith
  linarith only [hg,mul_le_mul_of_nonneg_left hm hs]

theorem finite_comparison {L : Ladder} {E s : ℝ} (he : 4 ≤ E)
    (hs : 0.97 ≤ s) (hs' : s ≤ 1) (hk : 1 ≤ L.n E)
    (ha : 2*L.n E*(L.n E+1:ℝ)+L.n E*(0.022*L.n E+0.1) ≤ L.pre (L.n E)) :
    L.moment s E < weyl.moment s E := by
  have hp : 0 < E := by linarith
  have ht := L.upper_tangent hp hs hs'
  have hu := weyl_floor he (by linarith : 0 < s) hs'
  have hm : L.mean E ≤ L.n E*E-2*L.n E*(L.n E+1:ℝ)-L.n E*(0.022*L.n E+0.1) := by
    rw [Ladder.mean,Ladder.bill]
    linarith only [ha]
  have hv := finite_gate hp.le (by exact_mod_cast hk : 1 ≤ (L.n E:ℝ))
    (sub_nonneg.mpr hs') (by linarith) hm (weyl_best _ _)
  apply (mul_lt_mul_iff_right₀ hp).mp
  exact ht.trans_lt ((mul_lt_mul_of_pos_left hv (Real.rpow_pos_of_pos hp s)).trans_le hu)

end FlatContainers.Phase

