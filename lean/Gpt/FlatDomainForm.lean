import Gpt.FlatDomainDiagonal

/-!
Variational eigenvalues as infima over injective complex-linear maps.
The domain is an arbitrary (possibly nonclosed) subspace of the
ambient L² space. Its gradient takes values in a second Hilbert space.
-/
noncomputable section
namespace FlatContainers.Variational

structure Form (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  domain : Submodule ℂ H
  gradient : domain →ₗ[ℂ] K

namespace Form
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : Form H K) {j : ℕ} {b : ℝ}

def admissible (j : ℕ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ R : Coeff j →ₗ[ℂ] T.domain, Function.Injective R ∧
    ∀ x, ‖T.gradient (R x)‖^2 ≤ b * ‖R x‖^2}

def level (j : ℕ) := sInf (T.admissible j)

lemma minmax (hb : b ∈ T.admissible j) : T.level j ≤ b :=
  csInf_le ⟨0,fun _ h => h.1⟩ hb

lemma sphere (R : Coeff j →ₗ[ℂ] T.domain) (hb : 0 ≤ b)
    (hu : ∀ x, ‖x‖ = 1 → 0 < ‖R x‖^2 ∧ ‖T.gradient (R x)‖^2 ≤ b * ‖R x‖^2) :
    Function.Injective R ∧ (∀ x, ‖T.gradient (R x)‖^2 ≤ b * ‖R x‖^2) ∧
    b ∈ T.admissible j ∧ T.level j ≤ b := by
  have hj : Function.Injective R := by
    intro x y he
    by_contra hn
    let c : ℂ := ((‖x-y‖⁻¹:ℝ):ℂ)
    have ht : ‖c • (x-y)‖ = 1 := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
    have hh := (hu _ ht).1
    rw [map_smul,map_sub,he,sub_self,smul_zero,norm_zero,zero_pow (by decide)] at hh
    exact lt_irrefl _ hh
  have hc : ∀ x, ‖T.gradient (R x)‖^2 ≤ b * ‖R x‖^2 := by
    intro x
    by_cases hz : x = 0
    · simp [hz]
    let c : ℂ := ((‖x‖⁻¹:ℝ):ℂ)
    have ht : ‖c • x‖ = 1 := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
    have hpos : 0 < ‖c‖^2 := by
      have hh := norm_pos_iff.mpr hz
      unfold c
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      positivity
    have hh := (hu _ ht).2
    rw [map_smul,map_smul,norm_smul,norm_smul,mul_pow,mul_pow,
      mul_left_comm b] at hh
    exact le_of_mul_le_mul_left hh hpos
  have htrial : b ∈ T.admissible j := ⟨hb,R,hj,hc⟩
  exact ⟨hj,hc,htrial,T.minmax htrial⟩

end Form
end FlatContainers.Variational
