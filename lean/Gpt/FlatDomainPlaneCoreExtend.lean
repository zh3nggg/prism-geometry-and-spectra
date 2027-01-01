import Gpt.FlatDomainPlaneCoreIndex

/-!
Extending a finite real trial by complex scalars preserves its bound.
The reverse implication allows an arbitrarily small increase in price.
-/
noncomputable section
namespace FlatContainers.PlaneCore
open Variational Sob
open scoped InnerProductSpace

variable {H K A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [AddCommGroup A] [Module ℝ A]
    {T : Form H K} {j n : ℕ} {a b : ℝ}

namespace RealPart
variable (R : RealPart T A) (W : (Fin j → ℝ) →ₗ[ℝ] A)

def extend : Coeff j →ₗ[ℂ] T.domain where
  toFun x := ∑ i, x i • R.view (W (Pi.basisFun ℝ (Fin j) i))
  map_add' x y := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,
    Finset.smul_sum,RingHom.id_apply]

lemma real_expand (x : Fin j → ℝ) :
    R.view (W x) = ∑ i, x i • R.view (W (Pi.basisFun ℝ (Fin j) i)) := by
  simpa only [map_sum,map_smul,Pi.basisFun_repr] using
    (congrArg (fun y => R.view (W y)) ((Pi.basisFun ℝ (Fin j)).sum_repr x)).symm

lemma extend_eq (x : Coeff j) :
    R.extend W x = R.view (W (fun i => (x i).re)) +
      Complex.I • R.view (W (fun i => (x i).im)) := by
  rw [real_expand,real_expand,Finset.smul_sum,← Finset.sum_add_distrib]
  change ∑ i, x i • R.view (W (Pi.basisFun ℝ (Fin j) i)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul]
  congr 1
  apply Complex.ext <;> simp

lemma to_complex (hw : Function.Injective W) (ha : 0 ≤ a)
    (he : ∀ x, ‖T.gradient (R.view (W x))‖^2 ≤ a*‖R.view (W x)‖^2) :
    a ∈ T.admissible j := by
  refine ⟨ha,R.extend W,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh := congrArg (fun u => ‖u‖^2) hx
    change ‖R.extend W x‖^2 = ‖(0:T.domain)‖^2 at hh
    rw [extend_eq,R.mass,norm_zero,zero_pow (by decide)] at hh
    have h₀ (y : Fin j → ℝ) (hy : ‖R.view (W y)‖^2 ≤ 0) : y = 0 := by
      have hy' := (norm_eq_zero.mp (show ‖R.view (W y)‖ = 0 by nlinarith [norm_nonneg (R.view (W y))]))
      exact hw (R.inj (by rw [map_zero,map_zero,hy']))
    have h₁ := h₀ (fun i => (x i).re) ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq hh)
    have h₂ := h₀ (fun i => (x i).im) ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq hh)
    ext i
    exact Complex.ext (congrFun h₁ i) (congrFun h₂ i)
  · intro x
    rw [extend_eq,R.mass,R.cost,mul_add]
    exact add_le_add (he _) (he _)

theorem to_real (ha : a ∈ T.admissible j) (hab : a < b) :
    ∃ B : (Fin j → ℝ) →ₗ[ℝ] A, Function.Injective B ∧
      ∀ x, ‖T.gradient (R.view (B x))‖^2 ≤ b*‖R.view (B x)‖^2 := by
  obtain ⟨B,hB⟩ := R.extract ha hab le_rfl
  refine ⟨B,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have hh := hB _ hn
    rw [hx,map_zero,zero] at hh
    exact lt_irrefl _ hh
  · intro x
    by_cases h : x = 0
    · simp [h]
    · exact (sub_neg.mp (hB x h)).le

end RealPart
end FlatContainers.PlaneCore

