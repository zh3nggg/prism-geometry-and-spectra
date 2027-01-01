import Gpt.FlatDomainFKPolynomial

/-!
Test the polynomial supersolution against f²/p. Its denominator is
positive throughout the open unit disk. Outside the compact support
of f this quotient is locally zero, even where p has a zero.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric Sob
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {x : ℂ} {f g : ℂ → ℝ} {s : ℝ}

namespace Radial
def ratio (f : ℂ → ℝ) (x : ℂ) := f x^2 / trial x

lemma ratio_support (f : ℂ → ℝ) : tsupport (ratio f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx h
  exact hx (by simp [ratio,show f x = 0 from h])

lemma ratio_smooth (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ ball (0:ℂ) 1) :
    ContDiff ℝ ∞ (ratio f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hf.contDiffAt.pow 2).div trial_smooth.contDiffAt (trial_pos (hs hx)).ne'
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    simp [ratio,image_eq_zero_of_notMem_tsupport hy]

lemma ratio_eq (hs : tsupport f ⊆ ball (0:ℂ) 1) (x : ℂ) :
    ratio f x * trial x = f x^2 := by
  by_cases hx : x ∈ tsupport f
  · exact div_mul_cancel₀ _ (trial_pos (hs hx)).ne'
  · simp [ratio,image_eq_zero_of_notMem_tsupport hx]

lemma linear (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ ball (0:ℂ) 1) (e x : ℂ) :
    D e (ratio f) x * trial x + ratio f x * D e trial x = 2 * f x * D e f x := by
  have hh := (along (ratio_smooth hf hs) e x).mul (along trial_smooth e x)
  have hfun : ((fun t : ℝ => ratio f (x+t • e)) * fun t : ℝ => trial (x+t • e)) =
      (fun t : ℝ => f (x+t • e)) ^ 2 := funext fun _ => ratio_eq hs _
  rw [hfun] at hh
  simp only [zero_smul,add_zero] at hh
  have he := hh.unique ((along hf e x).pow 2)
  simpa only [zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] using he

lemma pointwise (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ ball (0:ℂ) 1) (e x : ℂ) :
    D e (ratio f) x * D e trial x ≤ (D e f x)^2 := by
  by_cases hx : x ∈ tsupport f
  · have hp := trial_pos (hs hx)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    have h1 := congrArg (fun y => y * trial x * D e trial x) (linear hf hs e x)
    have h2 := congrArg (fun y => y * (D e trial x)^2) (ratio_eq hs x)
    linarith [sq_nonneg (trial x * D e f x - f x * D e trial x)]
  · have hz : x ∉ tsupport (D e (ratio f)) := fun h =>
      hx (ratio_support f (tsupport_fderiv_apply_subset ℝ _ h))
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
    exact sq_nonneg _

lemma ratio_compact (hc : HasCompactSupport f) : HasCompactSupport (ratio f) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (ratio_support _)

lemma coupled (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball (0:ℂ) 1) (e : ℂ) :
    Integrable (fun x => ratio f x * D e (D e trial) x) :=
  ((ratio_smooth hf hs).continuous.mul (continuous_D (D_smooth trial_smooth e) e)).integrable_of_hasCompactSupport
    (ratio_compact hc).mul_right

lemma directional (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball (0:ℂ) 1) (e : ℂ) :
    -(∫ x, ratio f x * D e (D e trial) x) ≤ ∫ x, (D e f x)^2 := by
  have hh := ratio_smooth hf hs
  have hg := D_smooth trial_smooth e
  have hr := ratio_compact hc
  have hi : Integrable (fun x => D e (ratio f) x * D e trial x) :=
    ((continuous_D hh e).mul hg.continuous).integrable_of_hasCompactSupport
      (support_D hr e).mul_right
  have hj : Integrable (fun x => D e f x ^ 2) := by
    simp_rw [sq]
    exact ((continuous_D hf e).mul (continuous_D hf e)).integrable_of_hasCompactSupport
      (support_D hc e).mul_right
  have he : (∫ x, ratio f x * D e (D e trial) x) = -∫ x, D e (ratio f) x * D e trial x :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi (coupled hf hc hs e)
      ((hh.continuous.mul hg.continuous).integrable_of_hasCompactSupport hr.mul_right)
      (fun x _ => hh.differentiable (by simp) x)
      (fun x _ => hg.differentiable (by simp) x)
  rw [he,neg_neg]
  exact integral_mono hi hj (pointwise hf hs e)

lemma comparison (hs : tsupport f ⊆ ball (0:ℂ) 1) (x : ℂ) :
    5.782*f x^2 ≤
      -(ratio f x * D 1 (D 1 trial) x + ratio f x * D Complex.I (D Complex.I trial) x) := by
  by_cases hx : x ∈ tsupport f
  · have hn : 0 ≤ ratio f x := div_nonneg (sq_nonneg _) (trial_pos (hs hx)).le
    rw [← ratio_eq hs x,← mul_add,← mul_neg,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (supersolution x) hn
  · simp [ratio,image_eq_zero_of_notMem_tsupport hx]

theorem picone (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball (0:ℂ) 1) :
    5.782*(∫ x, f x^2) ≤ (∫ x, (D 1 f x)^2) + ∫ x, (D Complex.I f x)^2 := by
  have h1 := coupled hf hc hs 1
  have h2 := coupled hf hc hs Complex.I
  have hi : Integrable (fun x => 5.782*f x^2) := by
    simp_rw [sq]
    exact ((hf.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right).const_mul _
  have he := integral_mono hi (h1.add h2).neg (comparison hs)
  simp only [Pi.neg_apply,Pi.add_apply] at he
  rw [integral_const_mul,integral_neg,integral_add h1 h2,neg_add] at he
  exact he.trans (add_le_add (directional hf hc hs 1) (directional hf hc hs Complex.I))

end Radial
end FlatContainers.Disk
#print axioms FlatContainers.Disk.Radial.picone
