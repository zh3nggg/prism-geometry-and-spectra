import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.Linarith

/-!
Two-point polarization in the plane. The complex plane is used as a
real Euclidean plane. A seam crossing on a line segment suffices to
preserve the Lipschitz constant and compare the two radii.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric EuclideanGeometry AffineSubspace
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {a b x y : ℂ} {f g : ℂ → ℝ} {L : ℝ≥0}

def mirror (a b : ℂ) : ℂ ≃ᵃⁱ[ℝ] ℂ := reflection (perpBisector a b)

@[simp] lemma mirror_mirror (a b x : ℂ) : mirror a b (mirror a b x) = x :=
  reflection_reflection _ _

@[simp] lemma mirror_left (a b : ℂ) : mirror a b a = b :=
  reflection_perpBisector_left _ _

@[simp] lemma mirror_right (a b : ℂ) : mirror a b b = a :=
  reflection_perpBisector_right _ _

lemma mirror_fix (h : dist x a = dist x b) : mirror a b x = x :=
  (reflection_eq_self_iff x).mpr (mem_perpBisector_iff_dist_eq.mpr h)

@[simp] lemma mirror_dist_left (a b x : ℂ) : dist (mirror a b x) a = dist x b := by
  unfold mirror
  rw [← dist_reflection (perpBisector a b),reflection_perpBisector_left]

@[simp] lemma mirror_dist_right (a b x : ℂ) : dist (mirror a b x) b = dist x a := by
  unfold mirror
  rw [← dist_reflection (perpBisector a b),reflection_perpBisector_right]

lemma crossing (hx : dist x a ≤ dist x b) (hy : dist y b ≤ dist y a) :
    ∃ z, dist z a = dist z b ∧ dist x z + dist z y = dist x y := by
  let p : ℝ → ℂ := AffineMap.lineMap x y
  let F (t : ℝ) := dist (p t) a - dist (p t) b
  have hp : Continuous p := by
    refine (LipschitzWith.of_dist_le_mul (K := nnDist x y) ?_).continuous
    intro t s
    rw [show dist (p t) (p s) = dist t s * dist x y from dist_lineMap_lineMap x y t s,
      mul_comm,coe_nnDist]
  have hc : Continuous F := (hp.dist continuous_const).sub (hp.dist continuous_const)
  have hl : F 0 ≤ 0 := by simpa [F,p,sub_nonpos] using hx
  have hr : 0 ≤ F 1 := by simpa [F,p,sub_nonneg] using hy
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨hl,hr⟩
  refine ⟨p t,sub_eq_zero.mp he,?_⟩
  unfold p
  rw [dist_left_lineMap,dist_lineMap_right,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  ring

lemma near (hab : ‖a‖ ≤ ‖b‖) (hx : dist x a ≤ dist x b) : ‖x‖ ≤ ‖mirror a b x‖ := by
  obtain ⟨z,hz,he⟩ := crossing (a := a) (b := b) (x := 0) (y := mirror a b x)
    (by simpa using hab) (by simpa using hx)
  have hm := (mirror a b).dist_map z x
  rw [mirror_fix hz] at hm
  rw [← dist_zero_left,← dist_zero_left (mirror a b x),← he,hm]
  exact dist_triangle _ _ _

lemma mirror_affine (a b : ℂ) :
    ⇑(mirror a b) = fun z => (mirror a b).linearIsometryEquiv z + mirror a b 0 := by
  funext z
  simpa only [vadd_eq_add,add_zero] using (mirror a b).map_vadd (0 : ℂ) z

lemma mirror_volume (a b : ℂ) : MeasurePreserving (mirror a b) volume volume := by
  rw [mirror_affine]
  exact (measurePreserving_add_right volume _).comp
    (mirror a b).linearIsometryEquiv.measurePreserving

lemma mirror_ae (hab : a ≠ b) : ∀ᵐ z ∂volume, dist z a ≠ dist z b := by
  have hs : perpBisector a b ≠ ⊤ := by
    intro h
    have hm : a ∈ perpBisector a b := by rw [h]; trivial
    have he := mem_perpBisector_iff_dist_eq.mp hm
    exact hab (dist_eq_zero.mp (he.symm.trans (dist_self _)))
  have hh : ∀ᵐ z ∂volume, z ∉ perpBisector a b :=
    ae_iff.mpr (by simpa using Measure.addHaar_affineSubspace volume _ hs)
  filter_upwards [hh] with z hz h
  exact hz (mem_perpBisector_iff_dist_eq.mpr h)

lemma mirror_deriv (a b z : ℂ) :
    HasFDerivAt (mirror a b) ((mirror a b).linearIsometryEquiv : ℂ →L[ℝ] ℂ) z := by
  rw [mirror_affine]
  exact (((mirror a b).linearIsometryEquiv : ℂ →L[ℝ] ℂ).hasFDerivAt).add_const _

lemma grad_mirror (h : DifferentiableAt ℝ f (mirror a b x)) :
    ‖fderiv ℝ (f ∘ mirror a b) x‖ = ‖fderiv ℝ f (mirror a b x)‖ := by
  rw [(h.hasFDerivAt.comp x (mirror_deriv a b x)).fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

end FlatContainers.Disk
#print axioms FlatContainers.Disk.mirror_volume
#print axioms FlatContainers.Disk.grad_mirror
