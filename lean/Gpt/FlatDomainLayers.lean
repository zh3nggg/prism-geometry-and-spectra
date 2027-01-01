import Prism.ContainerProof
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Physical section mass and reciprocal length need different measures.
The first estimate is a tail integral for the occupied mass, the
second is a distribution bound for the reciprocal coordinate.
-/
noncomputable section
namespace FlatContainers.Sections
open Real Set MeasureTheory Filter
open scoped ENNReal

def weight (s : ℝ) := Real.exp ((3/2)*max (s-3/2) 0)

def mass {X : Type*} [MeasurableSpace X] (μ : Measure X) (δ : X → ℝ) (t : ℝ) :=
  μ.real {x | t ≤ δ x}

lemma weight_one (s : ℝ) : 1 ≤ weight s :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (le_max_right _ _))

lemma weight_pos (s : ℝ) : 0 < weight s := zero_lt_one.trans_le (weight_one s)

lemma weight_cont : Continuous weight := by unfold weight; fun_prop

lemma sinh_growth {s : ℝ} (hs : 0 ≤ s) :
    Real.exp s * Real.sinh (9/4) ≤ Real.sinh (9/4+s) := by
  rw [Real.sinh_eq,Real.sinh_eq,Real.exp_add]
  have h := Real.exp_le_exp.mpr (show -(9/4+s) ≤ s+ -(9/4) by linarith only [hs])
  rw [Real.exp_add] at h
  linarith only [h]

lemma large_weight {r s : ℝ} (hr : 1 < r) (hw : r ≤ weight s) :
    3/2 + 2/3*Real.log r ≤ s := by
  unfold weight at hw
  have hh := (Real.log_le_iff_le_exp (zero_lt_one.trans hr)).mpr hw
  rcases le_total (s-3/2) 0 with h|h
  · rw [max_eq_right h] at hh
    linarith only [hh,Real.log_pos hr]
  · rw [max_eq_left h] at hh
    linarith only [hh]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {δ : X → ℝ} {r : ℝ}

lemma level_tail (hn : Slices.NoCut (mass μ δ)) (hr : 1 < r) :
    μ.real {x | r ≤ weight (δ x)} ≤
      ((10/3)/Real.sinh (9/4)^2)*r^(-2:ℝ) := by
  let t := 3/2 + 2/3*Real.log r
  have hr₀ := zero_lt_one.trans hr
  have hlog := Real.log_pos hr
  have ht : 0 < t := by unfold t; positivity
  have hm : μ.real {x | r ≤ weight (δ x)} ≤ mass μ δ t :=
    measureReal_mono (fun _ hx => large_weight hr hx)
  have he := sinh_growth hlog.le
  rw [Real.exp_log hr₀,show 9/4+Real.log r = 3*t/2 by unfold t; ring] at he
  have hs : 0 < Real.sinh (9/4) := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by norm_num)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hr₀ hs).le he 2)
    (show 0 ≤ mass μ δ t from measureReal_nonneg)
  have hh := hq.trans (hn t ht).le
  rw [Real.rpow_neg hr₀.le,Real.rpow_two,← div_eq_mul_inv]
  refine hm.trans ((le_div_iff₀ (by positivity)).mpr
    ((le_div_iff₀ (by positivity)).mpr ?_))
  linarith only [hh]

lemma weighted_mass (hi : Integrable (fun x => weight (δ x)) μ)
    (hu : μ.real univ ≤ 1) (hn : Slices.NoCut (mass μ δ)) :
    (∫ x, weight (δ x) ∂μ) ≤ 1+(10/3)/Real.sinh (9/4)^2 := by
  let f (r : ℝ) := μ.real {x | r ≤ weight (δ x)}
  let C := (10/3)/Real.sinh (9/4)^2
  rw [hi.integral_eq_integral_meas_le (Eventually.of_forall fun x => (weight_pos (δ x)).le)]
  change (∫ r in Ioi (0:ℝ), f r) ≤ 1+C
  by_cases hf : IntegrableOn f (Ioi 0)
  · have hf' := hf.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
    rw [← intervalIntegral.integral_interval_add_Ioi hf hf',
      intervalIntegral.integral_of_le zero_le_one]
    apply add_le_add
    · have h₀ : (∫ _ : ℝ in Ioc 0 1, (1:ℝ)) = 1 := by simp
      refine le_trans ?_ h₀.le
      exact setIntegral_mono_on (hf.mono_set Ioc_subset_Ioi_self) (by simp)
        measurableSet_Ioc fun _ _ => (measureReal_mono (subset_univ _)).trans hu
    · have hi' := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
        (by norm_num : (0:ℝ) < 1)
      refine le_trans (setIntegral_mono_on hf' (hi'.const_mul C) measurableSet_Ioi
        (fun _ hr => level_tail hn hr)) ?_
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      norm_num
  · rw [integral_undef hf]
    unfold C
    positivity

lemma small_weight {s : ℝ} (hr : 0 < r) (hw : r ≤ (weight s)⁻¹) :
    s ≤ 3/2-(2/3)*Real.log r := by
  unfold weight at hw
  rw [← Real.exp_neg] at hw
  linarith only [(Real.log_le_iff_le_exp hr).mpr hw, le_max_left (s-3/2) 0]

lemma reciprocal_mass {N : ℕ}
    (hi : Integrable (fun x => (weight (δ x))⁻¹) μ)
    (hd : ∀ t ≥ 0, μ.real {x | δ x ≤ t} ≤ 2*(N:ℝ)*t) :
    (∫ x, (weight (δ x))⁻¹ ∂μ) ≤ 2*(N:ℝ)*(3/2+2/3) := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ (weight (δ x))⁻¹ :=
    Eventually.of_forall fun _ => inv_nonneg.mpr (weight_pos _).le
  have hb : ∀ᵐ x ∂μ, (weight (δ x))⁻¹ ≤ 1 :=
    Eventually.of_forall fun _ => inv_le_one_of_one_le₀ (weight_one _)
  rw [hi.integral_eq_integral_Ioc_meas_le hn hb]
  have hl : IntegrableOn Real.log (Ioc 0 1) := intervalIntegral.intervalIntegrable_log'.1
  have hc : IntegrableOn (fun _ : ℝ => (3/2:ℝ)) (Ioc 0 1) := by simp
  refine le_trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => measureReal_nonneg)
    ((hc.integrable.sub (hl.const_mul (2/3))).const_mul (2*(N:ℝ))) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hu := Real.log_nonpos hr.1.le hr.2
    exact (measureReal_mono (fun x hx => small_weight hr.1 hx)).trans
      (hd (3/2-2/3*Real.log r) (by linarith only [hu]))
  · simp only [Pi.sub_apply]
    rw [integral_const_mul,integral_sub hc (hl.const_mul (2/3)),integral_const_mul,
      ← intervalIntegral.integral_of_le (f := Real.log) zero_le_one,integral_log_from_zero]
    norm_num

end FlatContainers.Sections
