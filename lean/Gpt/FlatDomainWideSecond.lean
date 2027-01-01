import Gpt.FlatDomainWideNodal

/-!
The second Dirichlet level from the first. The proof uses balanced
smooth trials and a two-set arithmetic inequality. It does not need
individual eigenfunctions, a nodal decomposition theorem, or boundary
regularity.
-/
noncomputable section
namespace FlatContainers.PlaneCore.Positive
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {f g : Point → ℝ} {d : ℝ}

lemma two_prices {m a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : m ≤ a*x) (h₂ : m ≤ b*y) : 4*m ≤ (a+b)*(x+y) := by
  by_cases hm : m ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hm).trans
      (mul_nonneg (add_nonneg ha hb) (add_nonneg hx hy))
  have hh : 2*m ≤ a*y+b*x := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul h₁ h₂ (le_of_not_ge hm) (mul_nonneg ha hx),
      sq_nonneg (a*y-b*x)]
  linarith only [hh,h₁,h₂]

lemma sign_density (f : Point → ℝ) : density axes (-f) = density axes f := by
  funext x
  apply Finset.sum_congr rfl
  intro i _
  simp [D,fderiv_neg]

lemma both_budgets (h : Regular U) (hf : regular U f) :
    area (node f) + area (node (-f)) ≤ area U ∧
    budget f + budget (-f) ≤ kinetic volume axes f := by
  have hn : regular U (-f) := (PlaneCore.core U).neg_mem hf
  have hd : Disjoint (node f) (node (-f)) := by
    refine disjoint_left.mpr ?_
    intro x hp hq
    change 0 < f x at hp
    change 0 < -f x at hq
    linarith
  have hp := nodal_regular h hf
  have hq := nodal_regular h hn
  constructor
  · rw [← area_add hp hq hd]
    exact area_mono h (union_subset (nodal_subset hf) (nodal_subset hn))
  · rw [budget,budget,sign_density,← setIntegral_union hd hq.opens.measurableSet
      (int_density hf).integrableOn (int_density hf).integrableOn,kinetic]
    exact setIntegral_le_integral (int_density hf) (Eventually.of_forall (nonneg f))

lemma balanced_lower (h : Regular U) (hf : regular U f) (he : part f = part (-f)) :
    36.3 * mass volume f ≤ area U * kinetic volume axes f := by
  have hn : regular U (-f) := (PlaneCore.core U).neg_mem hf
  have h₂ := half_price h hn
  rw [← he] at h₂
  have hg (w : Point → ℝ) : 0 ≤ budget w := integral_nonneg (nonneg _)
  have hh := two_prices ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hg f) (hg (-f))
    (half_price h hf) h₂
  have hz := both_budgets h hf
  have hk := hh.trans (mul_le_mul hz.1 hz.2 (add_nonneg (hg _) (hg _))
    (show 0 ≤ area U from ENNReal.toReal_nonneg))
  linarith only [hk,split hf,he]

lemma bound (h : Regular U) {a : ℝ} (ha : a ∈ levels volume axes U 2) :
    36.3 ≤ area U * a := by
  obtain ⟨W,hw,hn,he⟩ := ha
  have : Module.Finite ℝ W := Module.finite_of_finrank_pos (by rw [hn]; decide)
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by simp [hn])
  let B : (Fin 2 → ℝ) →ₗ[ℝ] PlaneCore.core U := (Submodule.inclusion hw).comp L.toLinearMap
  have hi : Function.Injective B := (Submodule.inclusion_injective hw).comp L.injective
  obtain ⟨x,hx,hb⟩ := balance B
  have hz : (frame volume axes U).view (B x) ≠ 0 :=
    fun ht => hx (hi ((frame volume axes U).inj (by rw [map_zero,map_zero,ht])))
  have hm : 0 < mass volume (B x).val := by
    rw [← frame_mass volume axes (B x)]
    exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  apply le_of_mul_le_mul_right _ hm
  rw [mul_assoc]
  exact (balanced_lower h (B x).property hb).trans
    (mul_le_mul_of_nonneg_left (he _ (L x).property) ENNReal.toReal_nonneg)

theorem second (h : Body U) : 36.3 ≤ area U * eigen U 2 := by
  have hh : realPrice volume axes U 2 = eigen U 2 :=
    realPrice_eq volume axes h.opens h.inhabited (by decide)
  obtain ⟨a,ha⟩ := compact_trials volume axes h.opens h.inhabited 2
  rw [← hh]
  apply (div_le_iff₀' h.pos).mp
  refine le_csInf ⟨a+1,compact_to_real ha (lt_add_one a)⟩ ?_
  intro b hb
  exact (div_le_iff₀' h.pos).mpr (bound h.toRegular hb)

end FlatContainers.PlaneCore.Positive
#print axioms FlatContainers.PlaneCore.Positive.second

