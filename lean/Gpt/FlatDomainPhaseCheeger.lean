import Gpt.FlatDomainPhaseFlux

/-!
A sharp scalar L¹ inequality on arbitrarily many periods opened
in the plane. The support may occupy every horizontal position.
-/
noncomputable section
namespace FlatContainers.Phase.Scalar
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U X : Region} {q : ℕ} {g : Point → ℝ}

theorem cheeger (ho : c.Opened U) (hp : 4*√(volumeScale c U) < c.P)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Cells.cut c q U) (hn : ∀ z, 0 ≤ g z) :
    2*(∫ z, g z) ≤ √(volumeScale c U)*(∫ z, size g z) := by
  obtain ⟨A⟩ := cover ho hc hs
  let v := volumeScale c U
  have hv : 0 < v := scale_pos ho
  have hv' := Real.sqrt_pos.mpr hv
  have hp' : 4/c.P < 1/√v := (div_lt_div_iff₀ c.pos hv').mpr (by rw [one_mul]; exact hp)
  have he : 2*(1/√v)*(∫ z, g z) ≤ ∫ z, size g z := by
    have hc' : Continuous (fun k : ℝ => 2*k*(∫ z, g z)) := by fun_prop
    apply le_of_tendsto (hc'.continuousWithinAt (x:=1/√v) (s:=Iio (1/√v)))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp')] with k hk hkp
    change k < 1 / √v at hk
    change 4/c.P < k at hkp
    have hk0 : 0 < k := lt_trans (div_pos (by norm_num) c.pos) hkp
    have ha : k^2*area (c.slit U 0) < π := by
      have hh := pow_lt_pow_left₀ ((lt_div_iff₀ hv').mp hk)
        (mul_nonneg hk0.le hv'.le) (by decide : (2:ℕ) ≠ 0)
      rw [mul_pow,Real.sq_sqrt hv.le,one_pow] at hh
      have hV : area (c.slit U 0) = v * π := (div_mul_cancel₀ _ Real.pi_pos.ne').symm
      rw [hV,← mul_assoc]
      exact mul_lt_of_lt_one_left Real.pi_pos hh
    obtain ⟨F⟩ := field_exists A.continuous A.volume_prod.1 A.nonneg (A.total ho) ha
    exact flux A hg hc hs hn hk0 ((div_lt_iff₀ c.pos).mp hkp) F
  have h : 2*(∫ z, g z) = √v*(2*(1/√v)*(∫ z, g z)) := by field_simp
  rw [h]
  exact mul_le_mul_of_nonneg_left he hv'.le

namespace Trial
variable (u : Trial X)

def saving (z : Point) := 2*u.f z - u.f z*u.f z

lemma saving_smooth : ContDiff ℝ ∞ u.saving :=
  (contDiff_const.mul u.smooth).sub (u.smooth.mul u.smooth)

lemma saving_support : tsupport u.saving ⊆ tsupport u.f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have h₀ := image_eq_zero_of_notMem_tsupport h
  exact hx (by simp [saving,h₀])

lemma saving_compact : HasCompactSupport u.saving :=
  u.compact.of_isClosed_subset (isClosed_tsupport _) u.saving_support

lemma saving_pos (z : Point) : 0 ≤ u.saving z := by
  obtain ⟨h₀,h₁⟩ := u.unit z
  exact sub_nonneg.mpr (by nlinarith only [h₀,mul_le_mul_of_nonneg_left h₁ h₀])

lemma saving_D (z e : Point) :
    D e u.saving z = (2*(1-u.f z)) * D e u.f z := by
  have h := (u.smooth.differentiable (by simp) z).hasFDerivAt
  have he := (h.const_mul (2:ℝ)).sub (h.mul h)
  change fderiv ℝ ((fun x => 2*u.f x)-u.f*u.f) z e = _
  rw [he.fderiv]
  simp [D]
  ring

lemma square_pos (z : Point) : 0 ≤ square u.f z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma saving_size (z : Point) :
    size u.saving z = 2*(1-u.f z)*√(square u.f z) := by
  have he : square u.saving z = (2*(1-u.f z))^2*square u.f z := by
    simp only [square,saving_D]
    ring
  rw [size,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (u.unit z).2))]

end Trial
end FlatContainers.Phase.Scalar
#print axioms FlatContainers.Phase.Scalar.cheeger
