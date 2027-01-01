import Gpt.FlatDomainDiagonal
import Gpt.FlatDomainPush

/-!
Input data on an orthonormal list of eigensections. These are local
section estimates, identities of quadratic forms and integrability.
No operator-norm estimates for the weighted maps are assumed.
-/
noncomputable section
namespace FlatContainers.Variational
open Real MeasureTheory Sections Sections.Family
open scoped NNReal InnerProductSpace

variable {N j : ℕ}

structure Modes (f : Family) (p : Partition f.B N) (a : Fin j → ℝ)
    (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  basis : Coeff j →ₗᵢ[ℂ] H
  eta : Coeff j →L[ℂ] H
  grad : Coeff j →L[ℂ] K
  n : Coeff j → ℝ → ℝ
  q : Coeff j → ℝ → ℝ
  r : Coeff j → ℝ → ℝ
  original : ∀ x, f.Test (n x) (q x)
  weighted : ∀ x, f.Test (damp p (n x)) (r x)
  fk : ∀ x, f.Pieces p (damp p (n x)) (r x)
  mass : ∀ x, (∫ s, n x s ∂f.base) = ‖x‖^2
  energy : ∀ x, (∫ s, q x s ∂f.base) = (⟪diag a x,x⟫_ℂ).re
  eta_mass : ∀ x, (∫ s, damp p (n x) s ∂f.base) = ‖eta x‖^2
  eta_energy : ∀ x, (∫ s, r x s ∂f.base) = ‖grad x‖^2
  ims : ∀ x, ‖grad x‖^2 = (⟪eta (diag a x),eta x⟫_ℂ).re +
    ∫ s, f.cost (n x) s * (1+(axis p s:ℝ)) ∂f.base

namespace Modes
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {f : Family} {p : Partition f.B N} {a : Fin j → ℝ} {μ E : ℝ}
    (d : Modes f p a H K)

def M := ‖d.eta‖^2

def Y := ‖d.grad‖^2

lemma mass_bound (x : Coeff j) : ‖d.eta x‖^2 ≤ d.M * ‖x‖^2 := op_square d.eta x

lemma energy_bound (x : Coeff j) : ‖d.grad x‖^2 ≤ d.Y * ‖x‖^2 := op_square d.grad x

lemma ims_split (x : Coeff j) :
    ‖d.grad x‖^2 = (⟪d.eta (diag a x),d.eta x⟫_ℂ).re +
      ((∫ s, f.cost (d.n x) s ∂f.base) +
      (∫ s, f.cost (damp p (d.n x)) s ∂f.base)) := by
  rw [d.ims, ← integral_add (d.original x).integrable_cost (d.weighted x).integrable_cost,
    ← cost_damp]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [damp, mul_add,mul_one]

lemma original_cost (hμ : 18 ≤ μ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ)
    (x : Coeff j) :
    (∫ s, f.cost (d.n x) s ∂f.base) ≤ (0.228*μ+0.016*μ)*‖x‖^2 := by
  have hh := (d.original x).transverse hμ
  rw [d.energy,d.mass] at hh
  linarith only [hh,first_order (by linarith only [hμ] : 0 ≤ μ) ha x]

lemma eta_cost (hμ : 18 ≤ μ) (x : Coeff j) :
    (∫ s, f.cost (damp p (d.n x)) s ∂f.base) ≤
      (0.228*d.Y+0.016*μ*d.M)*‖x‖^2 := by
  have hh := (d.weighted x).transverse hμ
  rw [d.eta_energy,d.eta_mass] at hh
  linarith only [hh,d.energy_bound x,
    mul_le_mul_of_nonneg_left (d.mass_bound x) (by linarith only [hμ] : 0 ≤ μ)]

lemma coupled (hμ : 18 ≤ μ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) :
    d.Y ≤ μ*d.M+0.228*(μ+d.Y)+0.016*μ*(1+d.M) := by
  have h₀ : 0 ≤ μ := by linarith only [hμ]
  refine op_upper d.grad (by unfold M Y; positivity) (fun x => ?_)
  rw [d.ims_split]
  have hi : (⟪d.eta (diag a x),d.eta x⟫_ℂ).re ≤ μ*d.M*‖x‖^2 :=
    weighted_inner h₀ ha d.eta x
  linarith only [hi,d.original_cost hμ ha x,d.eta_cost hμ x]

lemma small_pieces (hE : 18 ≤ E) {p : Partition f.B (Slices.arcs E)}
    (d : Modes f p a H K) (hp : f.EqualMass p) : E*d.M ≤ 0.662*d.Y := by
  have he : 0 < E := by linarith only [hE]
  rw [mul_comm E,← le_div_iff₀ he]
  refine op_upper d.eta (by unfold Y; positivity) (fun x => ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  have hk := pieces_estimate hE hp (d.weighted x) (d.fk x)
  rw [d.eta_mass,d.eta_energy] at hk
  linarith only [hk,d.energy_bound x]

theorem bounds (hE : 18 ≤ E) {p : Partition f.B (Slices.arcs E)}
    (d : Modes f p a H K) (hp : f.EqualMass p)
    (hμ : 18 ≤ μ) (hμ' : μ ≤ E) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) :
    d.Y ≤ 2.46*μ ∧ d.M ≤ 1.63 ∧ 4*(0.228*d.Y+0.016*μ*d.M) ≤ 2.35*μ :=
  Flat.weighted (by linarith only [hμ]) hμ' (sq_nonneg _) (sq_nonneg _)
    (d.small_pieces hE hp) le_rfl le_rfl (d.coupled hμ ha)

end Modes
end FlatContainers.Variational
