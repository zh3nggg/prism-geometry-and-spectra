import Gpt.FlatDomainPhaseFiber

/-!
Integration by parts in the unbounded direction. There is no boundary
integral, since the argument takes place on the Euclidean cover.
-/
noncomputable section
namespace FlatContainers.Phase.Scalar
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def size (g : Point → ℝ) (z : Point) := √(square g z)

variable {c : Deck} {U : Region} {q : ℕ} {g : Point → ℝ}

lemma int_size (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (size g) := by
  have hh : Continuous (size g) :=
    (((continuous_D hg (1,0)).pow 2).add ((continuous_D hg (0,1)).pow 2)).sqrt
  apply hh.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro' (show IsCompact (tsupport g) from hc) (isClosed_tsupport _)
  intro x hx
  have h (e : Point) : D e g x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (tsupport_fderiv_apply_subset ℝ _ h))
  simp [size,square,h]

lemma align (z : Point) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    R t * |D (1,0) g z| - t * D (0,1) g z ≤ size g z := by
  apply Real.le_sqrt_of_sq_le
  let a := D (1,0) g z
  let b := D (0,1) g z
  change (R t*|a|-t*b)^2 ≤ a^2+b^2
  calc
    _ ≤ (R t^2+t^2)*(|a|^2+b^2) := by nlinarith only [sq_nonneg (R t*b+t*|a|)]
    _ = _ := by rw [R_sq ht,one_mul,sq_abs]

namespace Field
variable {w : ℝ → ℝ} {k : ℝ} (F : Field w k)

def lift (z : Point) := F.T z.2

lemma continuous_lift : Continuous F.lift := F.cont.comp continuous_snd

lemma continuous_speed (hw : Continuous w) : Continuous (speed F.T w k) :=
  (continuous_const.mul hw).div (continuous_const.mul (R_cont.comp F.cont))
    (fun y => (mul_pos (by norm_num) (R_pos (F.inside y))).ne')

lemma differentiable : Differentiable ℝ F.lift :=
  by
    have h : Differentiable ℝ F.T := fun t => (F.moving t).differentiableAt
    exact h.comp differentiable_snd

lemma vertical_speed (z : Point) : D (0,1) F.lift z = speed F.T w k z.2 := by
  have hl : HasDerivAt (fun t => (z.1,t)) ((0,1):Point) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' z.2)
  have h : HasDerivAt (fun t => F.lift (z.1,t)) (D (0,1) F.lift z) z.2 :=
    (F.differentiable (z.1,z.2)).hasFDerivAt.comp_hasDerivAt z.2 hl
  exact h.unique (F.moving _)

lemma int_right (hw : Continuous w) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun z : Point => speed F.T w k z.2 * g z) :=
  (((F.continuous_speed hw).comp continuous_snd).mul hg.continuous).integrable_of_hasCompactSupport
    hc.mul_left

lemma int_top (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun z : Point => F.lift z * D (0,1) g z) :=
  (F.continuous_lift.mul (continuous_D hg _)).integrable_of_hasCompactSupport
    (support_D hc _).mul_left

lemma int_side (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun z : Point => R (F.T z.2)*|D (1,0) g z|) := by
  have hs : HasCompactSupport (fun z => |D (1,0) g z|) := by
    simpa only [Real.norm_eq_abs] using (support_D hc (1,0)).norm
  exact ((R_cont.comp F.continuous_lift).mul (continuous_D hg _).abs).integrable_of_hasCompactSupport
    hs.mul_left

lemma integrate (hw : Continuous w) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ z : Point, speed F.T w k z.2 * g z) = - ∫ z, F.lift z * D (0,1) g z := by
  have h₀ : Integrable (fun z => D (0,1) F.lift z * g z) := by
    simp_rw [F.vertical_speed]
    exact F.int_right hw hg hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    h₀ (F.int_top hg hc)
    ((F.continuous_lift.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => F.differentiable x) (fun x _ => hg.differentiable (by simp) x)
  change (∫ z, F.lift z * D (0,1) g z) = - ∫ z, D (0,1) F.lift z * g z at h
  simp_rw [F.vertical_speed] at h
  rw [h,neg_neg]

end Field

lemma flux (A : Cover c q g U) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Cells.cut c q U) (hn : ∀ z, 0 ≤ g z)
    {k : ℝ} (hk : 0 < k) (hp : 4 < k*c.P) (F : Field A.width k) :
    2*k*(∫ z, g z) ≤ ∫ z, size g z := by
  let μ : Measure ℝ := volume
  have h₀ : Integrable g (μ.prod μ) := hg.continuous.integrable_of_hasCompactSupport hc
  have h₁ : Integrable (fun z : Point => R (F.T z.2)*|D (1,0) g z|) (μ.prod μ) :=
    F.int_side hg hc
  have h₂ : Integrable (fun z : Point => speed F.T A.width k z.2 * g z) (μ.prod μ) :=
    F.int_right A.continuous hg hc
  have hh := integral_mono (h₀.integral_prod_right.const_mul (2*k))
    (h₁.integral_prod_right.add h₂.integral_prod_right) (by
      intro y
      simp only [Pi.add_apply,integral_const_mul]
      exact fiber A hg hs hn hk hp F y)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add h₁.integral_prod_right h₂.integral_prod_right,
    ← integral_prod_symm g h₀,← integral_prod_symm _ h₁,← integral_prod_symm _ h₂] at hh
  have hm := integral_mono ((F.int_side hg hc).sub (F.int_top hg hc)) (int_size hg hc)
    (fun z => align z _ (F.inside z.2))
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (F.int_side hg hc) (F.int_top hg hc),sub_eq_add_neg,← F.integrate A.continuous hg hc] at hm
  exact hh.trans hm

end FlatContainers.Phase.Scalar
