import Gpt.FlatDomainSobPlane
import Gpt.FlatDomainSobIMS

/-!
Test the weak Dirichlet equation with the square of a multiplier.
The energy identities for an entire list are consequences of this
single equation, including for a multiplier that changes the domain.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open MeasureTheory Set Filter Sections Sections.Family Variational Sob
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U V : Region} {j : ℕ} {a : Fin j → ℝ}
    {φ : Point → ℝ} {ψ : Fin 2 → Point → ℝ}

structure Initial (U : Region) (a : Fin j → ℝ) where
  B : Coeff j →ₗ[ℂ] H10 ℂ volume axes U
  ortho : ∀ x, ‖(B x).val‖ = ‖x‖
  weak : ∀ x v, ⟪grad ℂ volume axes U (B x),grad ℂ volume axes U v⟫_ℂ =
    ⟪(B (diag a x)).val,v.val⟫_ℂ

namespace Initial

variable (b : Initial U a)

def basis : Coeff j →ₗᵢ[ℂ] H :=
  ⟨(H10 ℂ volume axes U).subtype.comp b.B,b.ortho⟩

lemma energy (x : Coeff j) :
    ‖grad ℂ volume axes U (b.B x)‖^2 = (⟪diag a x,x⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),b.weak]
  exact congrArg Complex.re (b.basis.inner_map_map (diag a x) x)

def R (s : Scheme volume axes U V φ ψ) :
    Coeff j →ₗ[ℂ] (form V).domain := (s.restrict ℂ).comp b.B

def Z (s : Scheme volume axes U V φ ψ) (hv : V ⊆ U) : Coeff j →ₗ[ℂ] H :=
  (H10 ℂ volume axes U).subtype.comp ((s.twice hv ℂ).comp b.B)

lemma overlap (s : Scheme volume axes U V φ ψ) (hv : V ⊆ U) (x : Coeff j) :
    (⟪b.basis x,b.Z s hv x⟫_ℂ).re = ‖b.R s x‖^2 :=
  s.overlap hv (b.B x)

lemma cut_energy (s : Scheme volume axes U V φ ψ) (hv : V ⊆ U) (x : Coeff j) :
    ‖(form V).gradient (b.R s x)‖^2 =
    (⟪b.basis (diag a x),b.Z s hv x⟫_ℂ).re + Sob.cost ψ (b.B x).val := by
  have he := s.ims hv (b.B x)
  rw [b.weak] at he
  exact he

def weighted (s : Scheme volume axes U U φ ψ) : Coeff j →L[ℂ] H :=
  ((H10 ℂ volume axes U).subtype.comp (b.R s)).toContinuousLinearMap

def gradient (s : Scheme volume axes U U φ ψ) : Coeff j →L[ℂ] K :=
  ((form U).gradient.comp (b.R s)).toContinuousLinearMap

lemma weighted_energy (s : Scheme volume axes U U φ ψ) (x : Coeff j) :
    ‖b.gradient s x‖^2 = (⟪b.weighted s (diag a x),b.weighted s x⟫_ℂ).re +
      Sob.cost ψ (b.B x).val := by
  have he : ⟪b.weighted s (diag a x),b.weighted s x⟫_ℂ =
      ⟪b.basis (diag a x),b.Z s Subset.rfl x⟫_ℂ :=
    s.bounded.self (b.B (diag a x)).val (s.bounded.mul ℂ (b.B x).val)
  rw [he]
  exact b.cut_energy s Subset.rfl x

end Initial
end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.Initial.cut_energy
#print axioms FlatContainers.Plane.Dirichlet.Initial.weighted_energy
