import Gpt.FlatDomainPhaseCheeger

/-!
Converting the scalar L¹ inequality into the loss used in the Euclidean
comparison. Completion of a square gives the disk coefficient directly.
-/
noncomputable section
namespace FlatContainers.Phase.Scalar
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U X : Region} {q : ℕ} {v E t : ℝ}

namespace Trial
variable (u : Trial X)

lemma charge_integrable (h : Body X) (r : ℝ) :
    IntegrableOn (fun z => (1-u.f z)^2+r*square u.f z) X := by
  let d := fun z => (1-u.f z)^2+r*square u.f z-1
  have hc : Continuous d := by
    unfold d square
    have := u.smooth.continuous
    have h₀ := continuous_D u.smooth (1,0)
    have h₁ := continuous_D u.smooth (0,1)
    fun_prop
  have hd : HasCompactSupport d := by
    apply HasCompactSupport.intro' (show IsCompact (tsupport u.f) from u.compact)
      (isClosed_tsupport _)
    intro x hx
    have he (e : Point) : D e u.f x = 0 := image_eq_zero_of_notMem_tsupport
      (fun he => hx (tsupport_fderiv_apply_subset ℝ _ he))
    simp [d,square,he,image_eq_zero_of_notMem_tsupport hx]
  have hi : IntegrableOn d X := (hc.integrable_of_hasCompactSupport hd).integrableOn
  have h₁ : IntegrableOn (fun _ : Point => (1:ℝ)) X := integrableOn_const h.finite
  exact (hi.add h₁).congr (Eventually.of_forall (fun _ => sub_add_cancel _ _))

lemma point (hv : 0 < v) (ht : 0 < t) (z : Point) :
    2 + √v*size u.saving z - 2*u.saving z ≤
      (t+2)*((1-u.f z)^2+v/(t*(t+2))*square u.f z) := by
  rw [saving_size,saving]
  have hh : (√v*√(square u.f z))^2 = v*square u.f z := by
    rw [mul_pow,Real.sq_sqrt hv.le,Real.sq_sqrt (u.square_pos z)]
  have he : (t+2)*(v/(t*(t+2))*square u.f z) = v*square u.f z/t := by field_simp
  rw [mul_add,he]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne']
  linarith only [sq_nonneg (t*(1-u.f z)-√v*√(square u.f z)),hh]

lemma integrated (h : Body X) (hv : 0 < v) (ht : 0 < t)
    (hg : 2*(∫ z, u.saving z) ≤ √v*(∫ z, size u.saving z)) :
    2*area X/(t+2) ≤ charge u (v/(t*(t+2))) := by
  have h₀ : IntegrableOn (fun _ : Point => (2:ℝ)) X := integrableOn_const h.finite
  have h₁ : IntegrableOn (size u.saving) X :=
    (int_size u.saving_smooth u.saving_compact).integrableOn
  have h₂ : IntegrableOn u.saving X :=
    (u.saving_smooth.continuous.integrable_of_hasCompactSupport u.saving_compact).integrableOn
  have hh := integral_mono ((h₀.add (h₁.const_mul √v)).sub (h₂.const_mul 2))
    ((u.charge_integrable h (v/(t*(t+2)))).const_mul (t+2)) (u.point hv ht)
  have he : (∫ z in X, u.saving z) = ∫ z, u.saving z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx =>
      image_eq_zero_of_notMem_tsupport (fun hz => hx (u.inside (u.saving_support hz))))
  have he' : (∫ z in X, size u.saving z) = ∫ z, size u.saving z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hd (e : Point) : D e u.saving x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hz => hx (u.inside (u.saving_support (tsupport_fderiv_apply_subset ℝ _ hz))))
    simp [size,square,hd]
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  have hi : IntegrableOn (fun z => 2 + √v*size u.saving z) X := h₀.add (h₁.const_mul √v)
  rw [integral_sub hi (h₂.const_mul 2),
    integral_add h₀ (h₁.const_mul √v),setIntegral_const,integral_const_mul,
    integral_const_mul,integral_const_mul,he,he',smul_eq_mul] at hh
  rw [div_le_iff₀' (by positivity),charge,area]
  linarith only [hh,hg]

end Trial

theorem scalar_lower (ho : c.Opened U) (hp : 4*√(volumeScale c U) < c.P)
    (hq : 0 < q) (he : 0 < E) :
    2*area (Cells.cut c q U)/(1+√(1+3*E)) ≤ Scalar.loss (Cells.cut c q U) (volumeScale c U/(3*E)) := by
  let t := √(1+3*E)-1
  have ht : 0 < t := by
    rw [show t = √(1+3*E)-1 from rfl,sub_pos]
    exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hr : t*(t+2) = 3*E := by
    unfold t
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1+3*E)]
  apply Scalar.lower
  intro u
  have hh := u.integrated (Cells.cut_body c ho hq) (scale_pos ho) ht
    (cheeger ho hp u.saving_smooth u.saving_compact (u.saving_support.trans u.inside) u.saving_pos)
  rw [hr,show t+2 = 1+√(1+3*E) by unfold t; ring] at hh
  exact hh

end FlatContainers.Phase.Scalar
#print axioms FlatContainers.Phase.Scalar.scalar_lower
