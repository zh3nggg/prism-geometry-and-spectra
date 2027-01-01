import Gpt.FlatDomainSobGraph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith

/-!
A polynomial supersolution on the unit disk. The variable is 1.4455
times the squared radius. All coefficients are integers after the
constant normalization by 14400.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric Sob
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {x : ℂ} {f g : ℂ → ℝ} {s : ℝ}

lemma quad (x : ℂ) : ‖x‖^2 = x.re^2 + x.im^2 := by
  linarith [Complex.sq_norm_sub_sq_re x]

lemma dual_norm (F : ℂ →L[ℝ] ℝ) : ‖F‖^2 = (F 1)^2 + (F Complex.I)^2 := by
  obtain ⟨x,rfl⟩ := (InnerProductSpace.toDual ℝ ℂ).surjective F
  rw [LinearIsometryEquiv.norm_map,quad,InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  change x.re^2 + x.im^2 =
    ((1 * star x : ℂ).re)^2 + ((Complex.I * star x).re)^2
  simp [Complex.mul_re]

namespace Radial

def P (s : ℝ) := 14400-14400*s+3600*s^2-400*s^3+25*s^4-s^5
def Q (s : ℝ) := -14400+7200*s-1200*s^2+100*s^3-5*s^4
def T (s : ℝ) := 7200-2400*s+300*s^2-20*s^3

lemma residue (s : ℝ) : P s + Q s + s*T s = -s^5 := by unfold P Q T; ring

lemma deriv_P (s : ℝ) : HasDerivAt P (Q s) s := by
  have h := hasDerivAt_id' s
  convert ((((((h.const_mul 14400).const_sub 14400).add ((h.pow 2).const_mul 3600)).sub
    ((h.pow 3).const_mul 400)).add ((h.pow 4).const_mul 25)).sub (h.pow 5)) using 1
  · funext t; rfl
  unfold Q
  ring

lemma deriv_Q (s : ℝ) : HasDerivAt Q (T s) s := by
  have h := hasDerivAt_id' s
  convert (((((h.const_mul 7200).const_add (-14400)).sub
    ((h.pow 2).const_mul 1200)).add ((h.pow 3).const_mul 100)).sub
    ((h.pow 4).const_mul 5)) using 1
  · funext t; rfl
  unfold T
  ring

lemma positive (hs : s ∈ Icc (0:ℝ) 1.4455) : 0 < P s := by
  have ha : AntitoneOn P (Icc 0 1.4455) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (deriv_P _).continuousAt.continuousWithinAt)
      (fun x _ => (deriv_P _).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hh := interior_subset hx
    have hx3 := pow_le_pow_left₀ (show 0 ≤ x from hh.1) (show x ≤ 1.4455 from hh.2) 3
    rw [(deriv_P x).deriv]
    unfold Q
    linarith [hh.2,sq_nonneg x,show 0 ≤ x^4 by positivity]
  exact (show 0 < P 1.4455 by norm_num [P]).trans_le
    (ha hs (right_mem_Icc.mpr (by norm_num)) hs.2)

def radial (x : ℂ) := 1.4455*(x.re^2+x.im^2)
def slope (e x : ℂ) := 2*1.4455*(x.re*e.re+x.im*e.im)
def trial (x : ℂ) := P (radial x)

lemma nonneg (x : ℂ) : 0 ≤ radial x := by unfold radial; positivity

lemma trial_pos (hx : x ∈ ball (0:ℂ) 1) : 0 < trial x := by
  apply positive
  refine ⟨nonneg _,?_⟩
  have hh : ‖x‖ < 1 := by simpa using hx
  rw [radial,← quad]
  nlinarith [norm_nonneg x]

lemma trial_smooth : ContDiff ℝ ∞ trial := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold trial P radial
  fun_prop

lemma D_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (e : ℂ) : ContDiff ℝ ∞ (D e f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma along (hf : ContDiff ℝ ∞ f) (e x : ℂ) :
    HasDerivAt (fun t : ℝ => f (x+t • e)) (D e f x) 0 :=
  (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt e

lemma line_radial (e x : ℂ) :
    HasDerivAt (fun t : ℝ => radial (x+t • e)) (slope e x) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  simp only [radial,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  convert ((((h.mul_const e.re).const_add x.re).pow 2).add
    (((h.mul_const e.im).const_add x.im).pow 2)).const_mul 1.4455 using 1
  unfold slope
  ring

lemma line_slope (e x : ℂ) :
    HasDerivAt (fun t : ℝ => slope e (x+t • e)) (2*radial e) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  simp only [slope,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  convert ((((h.mul_const e.re).const_add x.re).mul_const e.re).add
    (((h.mul_const e.im).const_add x.im).mul_const e.im)).const_mul (2*1.4455) using 1
  unfold radial
  ring

lemma first (e x : ℂ) : D e trial x = Q (radial x) * slope e x := by
  have hh := (deriv_P (radial x)).comp_of_eq (0:ℝ) (line_radial e x) (by simp)
  exact (along trial_smooth e x).unique hh

lemma second (e x : ℂ) : D e (D e trial) x =
    T (radial x)*slope e x^2 + Q (radial x)*(2*radial e) := by
  have hh := ((deriv_Q (radial x)).comp_of_eq (0:ℝ) (line_radial e x) (by simp)).mul
    (line_slope e x)
  simp only [zero_smul,add_zero,Function.comp_def] at hh
  have ht := along (D_smooth trial_smooth e) e x
  simp only [first] at ht
  exact (ht.unique hh).trans (by ring)

theorem supersolution (x : ℂ) :
    5.782*trial x ≤ -(D 1 (D 1 trial) x + D Complex.I (D Complex.I trial) x) := by
  rw [second,second,trial]
  have hh : slope 1 x^2+slope Complex.I x^2 = 5.782*radial x := by
    simp [slope,radial]; ring
  have hd : 2*radial 1 + 2*radial Complex.I = 5.782 := by norm_num [radial]
  have hz : 0 ≤ radial x^5 := pow_nonneg (nonneg x) _
  linarith [residue (radial x),congrArg (fun y => T (radial x)*y) hh,
    congrArg (fun y => Q (radial x)*y) hd]

end Radial
end FlatContainers.Disk
#print axioms FlatContainers.Disk.Radial.trial_pos
#print axioms FlatContainers.Disk.Radial.supersolution
