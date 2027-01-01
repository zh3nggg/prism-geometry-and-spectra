import Prism.ContainerProof
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Scalar calculations for the pushforwards under η² of the measures
|u|² dV and (9/4)|u|² L⁻² dV. The coordinate y is η².
-/
noncomputable section
namespace FlatContainers.Variational
open Real MeasureTheory Set
open scoped NNReal

def χ (z : ℝ) (y : ℝ≥0) : ℝ := max (1 - (y:ℝ)/z) 0

def first (ρ : Measure ℝ≥0) := ∫ y, (y:ℝ) ∂ρ

def moment (ρ : Measure ℝ≥0) (z : ℝ) (n : ℕ) := ∫ y, χ z y ^ n ∂ρ

def derivative (ν : Measure ℝ≥0) (z : ℝ) :=
  ∫ y in {y : ℝ≥0 | (y:ℝ) < z}, (4/z^2) * (y:ℝ) * (1+(y:ℝ)) ∂ν

variable {ρ ν : Measure ℝ≥0} {z M : ℝ}

lemma integrable_chi [IsFiniteMeasure ρ] (hz : 0 < z) (n : ℕ) :
    Integrable (fun y => χ z y ^ n) ρ := by
  have hc : Continuous (fun y => χ z y ^ n) := by unfold χ; fun_prop
  apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
  filter_upwards with y
  have hh : 0 ≤ χ z y := le_max_right _ _
  have hb : χ z y ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg (show 0 ≤ (y:ℝ) by positivity) hz.le)) zero_le_one
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hh n)]
  exact pow_le_one₀ hh hb

lemma chi_lower (z : ℝ) (y : ℝ≥0) :
    1-(2/z)*(y:ℝ) ≤ χ z y ^ 2 := by
  have hm : 1 - (y:ℝ)/z ≤ χ z y := le_max_left _ _
  rw [show (2/z)*(y:ℝ) = 2*((y:ℝ)/z) by ring]
  linarith only [hm,sq_nonneg (χ z y-1)]

lemma chi_error (hz : 0 < z) (y : ℝ≥0) :
    1-2*χ z y^2+χ z y^4 ≤ (32/(27*z))*(y:ℝ) := by
  have h := Flat.pointwise (div_nonneg (show 0 ≤ (y:ℝ) by positivity) hz.le)
  change (1-χ z y^2)^2 ≤ _ at h
  rw [show (32/(27*z))*(y:ℝ) = 32*((y:ℝ)/z)/27 by ring]
  linarith only [h]

theorem cutoff_moments [IsFiniteMeasure ρ] (hz : 0 < z)
    (hi : Integrable (fun y : ℝ≥0 => (y:ℝ)) ρ)
    (hρ : ρ.real univ = 1) (hm : first ρ ≤ M) :
    1-2*M/z ≤ moment ρ z 2 ∧
    1-2*moment ρ z 2+moment ρ z 4 ≤ 32*M/(27*z) := by
  have h₂ := integrable_chi (ρ := ρ) hz 2
  have h₄ := integrable_chi (ρ := ρ) hz 4
  have h₁ := integrable_const (μ := ρ) (1:ℝ)
  constructor
  · have hh := integral_mono (h₁.sub (hi.const_mul (2/z))) h₂ (chi_lower z)
    simp only [Pi.sub_apply] at hh
    rw [integral_sub h₁ (hi.const_mul (2/z)), integral_const_mul,
      integral_const,hρ,one_smul] at hh
    refine le_trans ?_ hh
    rw [show 2*M/z = 2/z*M by ring]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hm (by positivity)) _
  · have hh := integral_mono ((h₁.sub (h₂.const_mul 2)).add h₄)
      (hi.const_mul (32/(27*z))) (chi_error hz)
    simp only [Pi.add_apply] at hh
    rw [integral_add (h₁.sub (h₂.const_mul 2)) h₄] at hh
    simp only [Pi.sub_apply] at hh
    rw [
      integral_sub h₁ (h₂.const_mul 2),integral_const,hρ,one_smul,
      integral_const_mul,integral_const_mul] at hh
    refine le_trans hh ?_
    rw [show 32*M/(27*z) = 32/(27*z)*M by ring]
    exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem derivative_bound (hz : 0 < z)
    (hi : Integrable (fun y : ℝ≥0 => (y:ℝ)) ν) :
    derivative ν z ≤ (1+1/z)/z * (4*first ν) := by
  let c := (4/z^2)*(1+z)
  let Y := {y : ℝ≥0 | (y:ℝ) < z}
  have hc : 0 ≤ c := by unfold c; positivity
  have he : MeasurableSet Y :=
    measurableSet_lt (by fun_prop) measurable_const
  have hu : derivative ν z ≤ ∫ y in Y, c*(y:ℝ) ∂ν := by
    refine integral_mono_of_nonneg ?_ (hi.const_mul c).integrableOn ?_
    · filter_upwards with y
      positivity
    · filter_upwards [ae_restrict_mem he] with y hy
      change (y:ℝ) < z at hy
      have hh := mul_le_mul_of_nonneg_left (add_le_add_right hy.le 1)
        (show 0 ≤ (4/z^2)*(y:ℝ) by positivity)
      unfold c
      linarith only [hh]
  refine hu.trans ((setIntegral_le_integral (hi.const_mul c)
    (Filter.Eventually.of_forall (fun y => mul_nonneg hc (show 0 ≤ (y:ℝ) by positivity)))).trans ?_)
  rw [integral_const_mul]
  unfold c first
  field_simp
  exact le_of_eq (by ring)

end FlatContainers.Variational
