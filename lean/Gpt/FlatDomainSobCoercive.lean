import Gpt.FlatDomainSobBlock

/-!
A nonzero vector orthogonal to the entire initial family must have
strictly higher Rayleigh quotient than the inclusive counting threshold.
This follows by adjoining one trial vector in the variational definition.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Block
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {U : Region} {n : ℕ} {t : ℝ} (b : Block U n t)

def plus (n : ℕ) : Coeff (n+1) ≃ₗ[ℂ] Coeff n × ℂ :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Coeff,Module.finrank_prod])

def enlarge (u : Domain U) : Coeff n × ℂ →ₗ[ℂ] Domain U :=
  b.R.coprod ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight u)

lemma add_scalar {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {x y : X} (c : ℂ) (h : ⟪x,y⟫_ℂ = 0) :
    ‖x+c • y‖^2 = ‖x‖^2 + ‖c‖^2 * ‖y‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,h,norm_smul,mul_pow]
  simp

lemma enlarge_mass {u : Domain U} (h : b.probe u = 0) (x : Coeff n × ℂ) :
    ‖b.enlarge u x‖^2 = ‖x.1‖^2 + ‖x.2‖^2 * ‖u‖^2 := by
  have he : ⟪b.R x.1,u⟫_ℂ = 0 := b.perp h _
  change ‖b.R x.1 + x.2 • u‖^2 = _
  exact (add_scalar x.2 he).trans (by rw [b.norm])

lemma enlarge_energy {u : Domain U} (h : b.probe u = 0) (x : Coeff n × ℂ) :
    ‖G U (b.enlarge u x)‖^2 = ‖G U (b.R x.1)‖^2 + ‖x.2‖^2 * ‖G U u‖^2 := by
  change ‖G U (b.R x.1 + x.2 • u)‖^2 = _
  rw [map_add,map_smul,norm_add_sq (𝕜 := ℂ),inner_smul_right,b.perp_grad h,norm_smul,mul_pow]
  simp

lemma enlarge_inj {u : Domain U} (h : b.probe u = 0) (hu : u ≠ 0) :
    Function.Injective (b.enlarge u) := by
  intro x y he
  have hz : ‖b.enlarge u (x-y)‖^2 = 0 := by simp [he]
  rw [b.enlarge_mass h] at hz
  have hh := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hz
  have hx := norm_eq_zero.mp (sq_eq_zero_iff.mp hh.1)
  have hy := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hh.2).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'))
  exact sub_eq_zero.mp (Prod.ext hx hy)

lemma coercive (hn : t < eigen U (n+1)) {u : Domain U} (h : b.probe u = 0)
    (hu : u ≠ 0) : t*‖u‖^2 < ‖G U u‖^2 := by
  by_contra! hle
  have ht := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hle)
    (sq_pos_of_pos (norm_pos_iff.mpr hu))
  apply hn.not_ge
  refine (form U).minmax ⟨ht,(b.enlarge u).comp (plus n).toLinearMap,
    (b.enlarge_inj h hu).comp (plus n).injective,?_⟩
  intro x
  let y := plus n x
  change ‖G U (b.enlarge u y)‖^2 ≤ t * ‖b.enlarge u y‖^2
  rw [b.enlarge_energy h,b.enlarge_mass h,mul_add,mul_left_comm t (‖y.2‖^2)]
  have he := b.upper y.1
  rw [b.norm] at he
  exact add_le_add he (mul_le_mul_of_nonneg_left hle (sq_nonneg _))

lemma lower (hn : t < eigen U (n+1)) {u : Domain U} (h : b.probe u = 0) :
    t*‖u‖^2 ≤ ‖G U u‖^2 := by
  by_cases hu : u = 0
  · simp [hu]
  exact (b.coercive hn h hu).le

end FlatContainers.Plane.Dirichlet.Block
#print axioms FlatContainers.Plane.Dirichlet.Block.coercive
