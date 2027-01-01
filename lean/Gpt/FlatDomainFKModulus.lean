import Gpt.FlatDomainFKDisk
import Gpt.FlatDomainSobPlane
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
The scalar disk argument applies to the modulus of a complex trial
after transport by the volume-preserving coordinate equivalence.
The comparison of the two gradients is proved direction by direction.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric Sob
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {x : ℂ} {f g : ℂ → ℝ} {s : ℝ}

open Plane

lemma modulus_slope {w : ℂ → ℂ} (hw : DifferentiableAt ℝ w x) (e : ℂ) :
    |D e (fun z => ‖w z‖) x| ≤ ‖D e w x‖ := by
  let f (z : ℂ) := ‖w z‖
  by_cases hx : w x = 0
  · have hm : IsLocalMin f x := Eventually.of_forall fun z => by
      change ‖w x‖ ≤ ‖w z‖
      rw [hx,norm_zero]
      exact norm_nonneg _
    rw [D,hm.fderiv_eq_zero]
    simp
  by_cases hf : DifferentiableAt ℝ f x
  · have h1 : HasDerivAt (fun t : ℝ => ‖w (x+t • e)‖) (D e f x) 0 :=
      hf.hasFDerivAt.hasLineDerivAt e
    have h2 : HasDerivAt (fun t : ℝ => w (x+t • e)) (D e w x) 0 :=
      hw.hasFDerivAt.hasLineDerivAt e
    have he := (h1.pow 2).unique h2.norm_sq
    simp only [zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
    have hh : ‖w x‖ * D e f x = ⟪w x,D e w x⟫_ℝ := by linarith
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
    have hl := abs_real_inner_le_norm (w x) (D e w x)
    rw [← hh,abs_mul,abs_of_nonneg (norm_nonneg _)] at hl
    exact hl
  · change |fderiv ℝ f x e| ≤ _
    rw [fderiv_zero_of_not_differentiableAt hf]
    simp

lemma gradient_bound {w : ℂ → ℂ} (hw : DifferentiableAt ℝ w x) :
    density (fun z => ‖w z‖) x ≤ ‖D 1 w x‖^2 + ‖D Complex.I w x‖^2 := by
  have hh (e) : D e (fun z => ‖w z‖) x^2 ≤ ‖D e w x‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (modulus_slope hw _) _
  rw [density,dual_norm]
  exact add_le_add (hh _) (hh _)

def lift (w : Point → ℂ) := w ∘ Complex.equivRealProdCLM

variable {w : Point → ℂ} {U : Plane.Region}

lemma lift_compact (hc : HasCompactSupport w) : HasCompactSupport (lift w) := by
  have ht := Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr hc
  refine HasCompactSupport.intro ht ?_
  intro z hz
  change w (Complex.equivRealProdCLM z) = 0
  exact image_eq_zero_of_notMem_tsupport hz

lemma lift_smooth (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (lift w) :=
  hw.comp Complex.equivRealProdCLM.contDiff

lemma lift_slope (hw : ContDiff ℝ ∞ w) (e x : ℂ) :
    D e (lift w) x = D (Complex.equivRealProdCLM e) w (Complex.equivRealProdCLM x) := by
  have hh := ((hw.differentiable (by simp) _).hasFDerivAt.comp x
    Complex.equivRealProdCLM.hasFDerivAt)
  rw [D,lift,hh.fderiv]
  rfl

lemma lift_profile (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ∃ L R, Profile L R (fun z => ‖lift w z‖) := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (lift_compact hc) (lift_smooth hw) (by simp)
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport (lift w)) from lift_compact hc).isBounded.exists_norm_le
  refine ⟨L,R,hL.norm,fun _ => norm_nonneg _,?_⟩
  intro z hz
  exact norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport (fun h => hz.not_ge (hR _ h)))

lemma lift_area (hu : Body U) (hs : tsupport w ⊆ U) :
    area (fun z => ‖lift w z‖) ≤ Plane.area U := by
  have he : volume (Complex.measurableEquivRealProd ⁻¹' U) = volume U :=
    Complex.volume_preserving_equiv_real_prod.measure_preimage hu.opens.measurableSet.nullMeasurableSet
  have hh : region (fun z => ‖lift w z‖) ⊆ Complex.measurableEquivRealProd ⁻¹' U :=
    fun z hz => hs (subset_tsupport w (norm_pos_iff.mp (show 0 < ‖lift w z‖ from hz)))
  exact ENNReal.toReal_mono hu.finite ((measure_mono hh).trans_eq he)

theorem scalar (hu : Body U) (hv : Plane.area U ≤ 3.14)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ U) :
    5.782*(∫ z, ‖w z‖^2) ≤ (∫ z, ‖D (1,0) w z‖^2) + ∫ z, ‖D (0,1) w z‖^2 := by
  obtain ⟨L,R,h⟩ := lift_profile hw hc
  have hm := plane h ((lift_area hu hs).trans hv)
  have he : mass (fun z => ‖lift w z‖) = ∫ z, ‖w z‖^2 :=
    Complex.volume_preserving_equiv_real_prod.integral_comp' (fun z => ‖w z‖^2)
  rw [he] at hm
  have hi (e : ℂ) : Integrable (fun z => ‖D e (lift w) z‖^2) := by
    simp_rw [sq]
    have hh := (continuous_D (lift_smooth hw) e).norm
    exact (hh.mul hh).integrable_of_hasCompactSupport
      (support_D (lift_compact hc) e).norm.mul_right
  have hr (e : ℂ) : (∫ z, ‖D e (lift w) z‖^2) = ∫ z, ‖D (Complex.equivRealProdCLM e) w z‖^2 := by
    simp_rw [lift_slope hw]
    exact Complex.volume_preserving_equiv_real_prod.integral_comp'
      (fun z => ‖D (Complex.equivRealProdCLM e) w z‖^2)
  refine hm.trans ?_
  have hb := integral_mono h.gradient_i ((hi 1).add (hi Complex.I))
    (fun z => gradient_bound ((lift_smooth hw).differentiable (by simp) z))
  simp only [Pi.add_apply] at hb
  rw [integral_add (hi 1) (hi Complex.I),hr,hr] at hb
  exact hb

end FlatContainers.Disk
#print axioms FlatContainers.Disk.scalar
