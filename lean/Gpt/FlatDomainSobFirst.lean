import Gpt.FlatDomainSobPlane

/-!
The one-dimensional Rayleigh test transfers a first-eigenvalue input
on a nonempty open set to every form vector. Empty pieces are included
using the support theorem.
-/
noncomputable section
namespace FlatContainers.Variational.Form
open Set

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : Form H K)

def column (u : T.domain) : Coeff 1 →ₗ[ℂ] T.domain where
  toFun x := x 0 • u
  map_add' x y := add_smul (x 0) (y 0) u
  map_smul' c x := mul_smul c (x 0) u

lemma bottom (u : T.domain) : T.level 1 * ‖u‖^2 ≤ ‖T.gradient u‖^2 := by
  by_cases hu : u = 0
  · simp [hu]
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hu)
  apply (le_div_iff₀ hp).mp
  refine T.minmax ⟨div_nonneg (sq_nonneg _) hp.le,T.column u,?_,?_⟩
  · intro x y he
    have hh : (x 0 - y 0) • u = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr he
    have hx := sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hu)
    ext i : 1
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hx
  · intro x
    change ‖T.gradient (x 0 • u)‖^2 ≤ _ * ‖x 0 • u‖^2
    rw [map_smul,norm_smul,norm_smul,mul_pow,mul_pow,mul_left_comm _ (‖x 0‖^2),
      div_mul_cancel₀ _ hp.ne']

end FlatContainers.Variational.Form

namespace FlatContainers.Plane.Dirichlet
open Set MeasureTheory Sob
open scoped ENNReal

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

abbrev Domain (U : Region) := H10 ℂ volume axes U

abbrev G (U : Region) := grad ℂ volume axes U

def First := ∀ U, Body U → 18.15 ≤ area U * eigen U 1

lemma fk {U : Region} (h : First) (hu : Regular U) (u : Domain U) :
    18.15*‖u.val‖^2 ≤ area U * ‖G U u‖^2 := by
  rcases U.eq_empty_or_nonempty with hv|hv
  · have hz : u.val = 0 := by
      apply Lp.ext
      filter_upwards [Sob.support u.property,Lp.coeFn_zero ℂ 2 (volume : Measure Point)]
        with x hx he
      rw [he,hx (by simp [hv])]
      rfl
    simp [hz,hv,empty_area]
  have hp := h U ⟨hu,hv⟩
  refine (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((form U).bottom u) (Body.pos ⟨hu,hv⟩).le

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.fk
