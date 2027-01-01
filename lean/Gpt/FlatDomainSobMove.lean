import Gpt.FlatDomainSobPlane
import Gpt.ShapeGapMove

/-!
Direct translation and homothety laws for the variational spectrum.
The shared scalar transport module supplies the action on the graph.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob Prism.ShapeGap.Transport
open scoped ENNReal Pointwise Topology

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j : ℕ} {a s : ℝ}

def carry (U : Region) (x : Point) (hs : 0 < s) :
    (form U).domain →ₗ[ℂ] (form (x +ᵥ (s • U))).domain :=
  ((move ℂ volume x hs).comp (form U).domain.subtype).codRestrict _
    (fun u => move_allowed x hs u.property)

lemma carry_inj (U : Region) (x : Point) (hs : 0 < s) :
    Function.Injective (carry U x hs) := by
  intro u v he
  exact Subtype.ext (move_inj x hs (congrArg Subtype.val he))

lemma carry_value (x : Point) (hs : 0 < s)
    (ha : a ∈ (form U).admissible j) :
    s⁻¹^2*a ∈ (form (x +ᵥ (s • U))).admissible j := by
  obtain ⟨hb,R,hi,he⟩ := ha
  refine ⟨mul_nonneg (sq_nonneg _) hb,(carry U x hs).comp R,
    (carry_inj U x hs).comp hi,?_⟩
  intro y
  let u : H10 ℂ volume axes U := R y
  change ‖grad ℂ volume axes _ (transport x hs u)‖^2 ≤
    s⁻¹^2*a * ‖move ℂ volume x hs u.val‖^2
  rw [move_gradient,move_norm]
  have hh : ‖grad ℂ volume axes U u‖^2 ≤ a*‖u.val‖^2 := he y
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (pow_nonneg hs.le _)) (sq_nonneg _)).trans_eq ?_
  ring

lemma carry_bound (hu : Body U) (x : Point) (hs : 0 < s) (j : ℕ) :
    s^2*eigen (x +ᵥ (s • U)) j ≤ eigen U j := by
  apply le_csInf (show ((form U).admissible j).Nonempty from
    finite_trials volume axes hu.opens hu.inhabited j)
  intro b hb
  have hh := (form _).minmax (carry_value x hs hb)
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg s)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hs.ne',one_pow,one_mul]

theorem translate (hu : Body U) (x : Point) (j : ℕ) :
    eigen (x +ᵥ U) j = eigen U j := by
  have h (V : Region) (hv : Body V) (y : Point) : eigen (y +ᵥ V) j ≤ eigen V j := by
    simpa using carry_bound hv y zero_lt_one j
  exact le_antisymm (h U hu x) (by simpa using h _ (hu.translate x) (-x))

theorem scale (hu : Body U) (hs : 0 < s) (j : ℕ) :
    s^2*eigen (s • U) j = eigen U j := by
  have h (V : Region) (hv : Body V) {t : ℝ} (ht : 0 < t) :
      t^2*eigen (t • V) j ≤ eigen V j := by
    simpa using carry_bound hv 0 ht j
  refine le_antisymm (h U hu hs) ?_
  have hi := h _ (hu.scale hs) (inv_pos.mpr hs)
  rw [inv_smul_smul₀ hs.ne',inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hs)] at hi
  exact hi

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.translate
#print axioms FlatContainers.Plane.Dirichlet.scale
