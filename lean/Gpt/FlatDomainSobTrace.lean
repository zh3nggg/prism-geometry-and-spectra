import Gpt.FlatDomainSobMoments
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
Sections of a general Sobolev vector. The input specifies the
disintegration of the function and of its gradient and the local
one-dimensional estimate. The density of the weighted vector is
inferred from uniqueness of integrals on measurable sets.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter Sections Sections.Family Variational
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ} {u : Wave 𝕜 μ} {g : Grad 𝕜 μ d}
    {C : ℝ} {f : Family} {p : Partition f.B N} {n : ℝ → ℝ} {r : E → ℝ}

structure Trace (f : Family) (r : E → ℝ) (u : Wave 𝕜 μ) (g : Grad 𝕜 μ d) where
  n : ℝ → ℝ
  q : ℝ → ℝ
  test : f.Test n q
  slice : Slice f r u n
  localEnergy : ∀ A : Set ℝ, MeasurableSet A →
    (∫ s in A, q s ∂f.base) = ∑ i, ∫ x in r ⁻¹' A, ‖g i x‖^2 ∂μ

lemma Trace.energy (t : Trace f r u g) : (∫ s, t.q s ∂f.base) = ‖g‖^2 := by
  simpa only [setIntegral_univ,preimage_univ,← wave_norm,PiLp.norm_sq_eq_of_L2]
    using t.localEnergy univ MeasurableSet.univ

lemma Slice.localMass (h : Slice f r u n) {A : Set ℝ} (ha : MeasurableSet A) :
    (∫ s in A, n s ∂f.base) = ∫ x in r ⁻¹' A, ‖u x‖^2 ∂μ := by
  rw [← integral_indicator ha,← integral_indicator (ha.preimage h.chart)]
  have he := h.apply ((measurable_const (a := (1:ℝ))).indicator ha)
  refine Eq.trans ?_ (he.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ A <;> simp [hs]
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hs : r x ∈ A <;> simp [hs]

lemma Slice.dampMass (h : Slice f r u n) (b : Bound μ C (eta p ∘ r))
    {A : Set ℝ} (ha : MeasurableSet A) :
    (∫ s in A, damp p n s ∂f.base) = ∫ x in r ⁻¹' A, ‖b.mul 𝕜 u x‖^2 ∂μ := by
  have hm : Measurable (fun s => (axis p s:ℝ)) :=
    measurable_coe_nnreal_real.comp (axis_meas p)
  have he := h.apply (hm.indicator ha)
  rw [← integral_indicator ha,← integral_indicator (ha.preimage h.chart)]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ A <;> simp [hs,damp]
  · apply integral_congr_ae
    filter_upwards [b.act u] with x hx
    by_cases hs : r x ∈ A
    · rw [indicator_of_mem hs,indicator_of_mem (show x ∈ r ⁻¹' A from hs),hx,
        norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      rfl
    · simp [hs]

lemma damp_integrable (p : Partition f.B N) (hn : Integrable n f.base) :
    Integrable (damp p n) f.base := by
  have hc : Continuous (fun s => (axis p s:ℝ)) := by
    have hh := p.continuous
    unfold axis
    fun_prop
  obtain ⟨B,hB⟩ :=
    (isCompact_Icc : IsCompact (Icc 0 f.B)).exists_bound_of_continuousOn hc.continuousOn
  have hh : ∀ᵐ s ∂f.base, s ∈ Ioc 0 f.B := ae_restrict_mem measurableSet_Ioc
  apply (hn.norm.mul_const B).mono' (hn.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards [hh] with s hs
  change ‖n s * (axis p s:ℝ)‖ ≤ ‖n s‖ * B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _ (Ioc_subset_Icc_self hs)) (norm_nonneg _)

lemma Trace.damped (t : Trace f r u g) (b : Bound μ C (eta p ∘ r))
    {g' : Grad 𝕜 μ d} (v : Trace f r (b.mul 𝕜 u) g') :
    f.Test (damp p t.n) v.q := by
  have hi := damp_integrable p t.test.integrable
  have he : damp p t.n =ᵐ[f.base] v.n := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi v.test.integrable ?_
    intro A ha _
    rw [t.slice.dampMass b ha,v.slice.localMass ha]
  refine ⟨t.test.measurable.mul (measurable_coe_nnreal_real.comp (axis_meas p)),
    fun x => mul_nonneg (t.test.positive x) (NNReal.coe_nonneg _),
    hi,v.test.energy,v.test.nonnegative,?_⟩
  filter_upwards [he,v.test.vertical] with x hx hv
  rw [hx]
  exact hv

end FlatContainers.Sob
