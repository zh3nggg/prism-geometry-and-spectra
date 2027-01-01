import Gpt.FlatDomainPhaseArc

/-!
A horizontal section that misses a point has a variation bound.
A full section supplies the required rate by vertical motion alone.
-/
noncomputable section
namespace FlatContainers.Phase.Scalar
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {q : ℕ} {g : Point → ℝ}

lemma horizontal (hg : ContDiff ℝ ∞ g) (y x : ℝ) :
    HasDerivAt (fun t => g (t,y)) (D (1,0) g (x,y)) x := by
  have hh : HasDerivAt (fun t => (t,y)) ((1,0):Point) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
  exact ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt x hh

lemma vertical (hg : ContDiff ℝ ∞ g) (x y : ℝ) :
    HasDerivAt (fun t => g (x,t)) (D (0,1) g (x,y)) y := by
  have hh : HasDerivAt (fun t => (x,t)) ((0,1):Point) y :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' y)
  exact ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt y hh

namespace Cover

variable (A : Cover c q g U)

lemma widths (y : ℝ) : A.width y = c.P ∨ ∃ z ∈ Icc 0 c.P, A.χ (z,y) ≠ 1 := by
  by_cases h : ∀ z ∈ Icc 0 c.P, A.χ (z,y) = 1
  · left
    have hh : EqOn (fun z => A.χ (z,y)) (fun _ => 1) (uIcc 0 c.P) := by
      rw [uIcc_of_le c.pos.le]
      exact h
    rw [width,intervalIntegral.integral_congr hh]
    simp
  exact Or.inr (by simpa only [not_forall,exists_prop] using h)

lemma vanish (x y : ℝ) (hz : A.χ (x,y) ≠ 1) :
    cyclic c q (fun t => g (t,y)) x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_contra h
  exact hz (A.covers i (Finset.mem_range.mp hi) (x,y) (by simpa using h))

lemma variation (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Cells.cut c q U) (y : ℝ)
    (hz : ∃ z ∈ Icc 0 c.P, A.χ (z,y) ≠ 1) :
    2*(∫ x, g (x,y)) ≤ A.width y * ∫ x, |D (1,0) g (x,y)| := by
  let G := fun x => g (x,y)
  let f := fun x => D (1,0) g (x,y)
  let H := fun x => |f x|
  have hc : Continuous G := hg.continuous.comp (continuous_id.prodMk continuous_const)
  have hc' : Continuous f := (continuous_D hg _).comp (continuous_id.prodMk continuous_const)
  have hi : Continuous H := hc'.abs
  have hb (x : ℝ) (hx : x ∉ Ioo 0 (q*c.P)) : (x,y) ∉ tsupport g :=
    fun h => hx (hs h).2
  have van (x : ℝ) (hx : x ∉ Ioo 0 (q*c.P)) : G x = 0 := by
    change g (x,y) = 0
    exact image_eq_zero_of_notMem_tsupport (hb x hx)
  have he : cyclic c q G 0 = cyclic c q G c.P := cyclic_end c q
    (van 0 (by simp)) (van _ (by simp))
  have ht := cyclic_full c q hc van
  have hd := cyclic_full c q hi (fun x hx => by
    have h : D (1,0) g (x,y) = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hb x hx (tsupport_fderiv_apply_subset ℝ _ hh))
    exact (congrArg (fun t : ℝ => |t|) h).trans abs_zero)
  obtain ⟨z,hz,hz'⟩ := hz
  have step (x : ℝ) (hx : x ∈ Icc 0 c.P) :
      2 * cyclic c q G x ≤ A.χ (x,y) * ∫ x, H x := by
    by_cases h : A.χ (x,y) = 1
    · rw [h,one_mul,← hd]
      exact both_arcs (cyclic_deriv c q (horizontal hg y)) (cyclic_cont c _ hc')
        (cyclic_cont c _ hi) (cyclic_bound c q) he hx hz (A.vanish z y hz')
    have hv : cyclic c q G x = 0 := A.vanish x y h
    rw [hv,mul_zero]
    exact mul_nonneg (A.unit _).1 (integral_nonneg (fun _ => abs_nonneg _))
  have hχ : Continuous (fun x => A.χ (x,y)) :=
    A.cont.comp (continuous_id.prodMk continuous_const)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) c.pos.le
    ((continuous_const.mul (cyclic_cont c q hc)).intervalIntegrable _ _)
    ((hχ.mul continuous_const).intervalIntegrable _ _) step
  simp only [Pi.mul_apply] at hh
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,ht] at hh
  exact hh

end Cover

lemma slice_algebra {R T w m h k P : ℝ}
    (hr : 0 < R) (hr' : R ≤ 1) (hw : 0 ≤ w) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hk : 0 < k) (hp : 4 < k*P) (ht : 2*R*T = k^2*w) (hc : w = P ∨ 2*m ≤ w*h) :
    2*k*m ≤ R*h+T*m := by
  rcases hc with hw'|hc
  · rw [hw'] at ht
    have h₀ : 2*k ≤ T := by
      apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) hr)
      rw [ht]
      linarith only [mul_lt_mul_of_pos_left hp hk,mul_le_mul_of_nonneg_right hr' hk.le]
    exact le_add_of_nonneg_of_le (mul_nonneg hr.le hh) (mul_le_mul_of_nonneg_right h₀ hm)
  rcases hw.eq_or_lt with hw|hw
  · rw [← hw,zero_mul] at hc
    have : m = 0 := by linarith only [hc,hm]
    rw [this,mul_zero,mul_zero,add_zero]
    exact mul_nonneg hr.le hh
  apply le_of_mul_le_mul_left _ (mul_pos hr hw)
  have h₀ := mul_le_mul_of_nonneg_left hc (sq_nonneg R)
  have h₁ := mul_nonneg (sq_nonneg (2*R-k*w)) hm
  linarith only [h₀,h₁,congrArg (fun x => x*w*m) ht]

lemma fiber (A : Cover c q g U) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Cells.cut c q U)
    (hn : ∀ z, 0 ≤ g z) {k : ℝ} (hk : 0 < k) (hp : 4 < k*c.P)
    (F : Field A.width k) (y : ℝ) :
    2*k*(∫ x, g (x,y)) ≤ R (F.T y)*(∫ x, |D (1,0) g (x,y)|) +
      speed F.T A.width k y*(∫ x, g (x,y)) := by
  have hr := R_pos (F.inside y)
  refine slice_algebra hr ?_ (A.nonneg y) (integral_nonneg (fun _ => hn _))
    (integral_nonneg (fun _ => abs_nonneg _)) hk hp ?_
    ((A.widths y).imp_right (A.variation hg hs y))
  · nlinarith only [R_sq (F.inside y),sq_nonneg (F.T y)]
  exact mul_div_cancel₀ _ (mul_pos (by norm_num : (0:ℝ) < 2) hr).ne'

end FlatContainers.Phase.Scalar
