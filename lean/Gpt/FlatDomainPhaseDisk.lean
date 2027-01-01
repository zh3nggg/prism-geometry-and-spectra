import Gpt.FlatDomainPhasePlanar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
A vertical calibration from the area distribution of the unit disk.
Every ordinate is strictly inside the disk, so the inverse derivative
is finite. The test density need only be continuous and integrable.
-/
noncomputable section
namespace FlatContainers.Phase.Scalar
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

def R (t : ℝ) := √(1-t^2)

lemma R_cont : Continuous R := by unfold R; fun_prop

lemma R_pos {t : ℝ} (h : t ∈ Ioo (-1:ℝ) 1) : 0 < R t := by
  apply Real.sqrt_pos.mpr
  nlinarith only [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]

lemma R_sq {t : ℝ} (h : t ∈ Ioo (-1:ℝ) 1) : R t ^ 2 + t^2 = 1 := by
  have hh : 0 < 1-t^2 := Real.sqrt_pos.mp (R_pos h)
  rw [R,Real.sq_sqrt hh.le,sub_add_cancel]

def primitive (t : ℝ) := ∫ z in (-1:ℝ)..t, 2 * R z

lemma initial : primitive (-1) = 0 := by simp [primitive]

lemma final : primitive 1 = π := by
  unfold primitive R
  rw [intervalIntegral.integral_const_mul,integral_sqrt_one_sub_sq]
  ring

lemma deriv_primitive (t : ℝ) : HasDerivAt primitive (2*R t) t := by
  have h : Continuous (fun t => 2 * R t) := continuous_const.mul R_cont
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma cont_primitive : Continuous primitive :=
  continuous_iff_continuousAt.mpr fun t => (deriv_primitive t).continuousAt

lemma strict : StrictMonoOn primitive (Ioo (-1:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) cont_primitive.continuousOn
  intro t ht
  rw [(deriv_primitive t).deriv]
  exact mul_pos (by norm_num) (R_pos (interior_subset ht))

lemma into_disk {z : ℝ} (hz : z ∈ Ioo 0 π) :
    ∃ t ∈ Ioo (-1:ℝ) 1, primitive t = z := by
  rw [← initial,← final] at hz
  exact intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 1) cont_primitive.continuousOn hz

lemma lift_cont {z T : ℝ → ℝ} (hc : Continuous z)
    (ht : ∀ y, T y ∈ Ioo (-1:ℝ) 1) (he : ∀ y, primitive (T y) = z y) :
    Continuous T := by
  rw [continuous_iff_continuousAt]
  intro y
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases h : -1 < a
    · have h' : a ∈ Ioo (-1:ℝ) 1 := ⟨h,ha.trans (ht y).2⟩
      have hh := strict h' (ht y) ha
      rw [he] at hh
      filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hh)] with x hx
      exact (strict.lt_iff_lt h' (ht x)).mp (by rw [he]; exact hx)
    exact Eventually.of_forall (fun x => lt_of_le_of_lt (not_lt.mp h) (ht x).1)
  intro a ha
  by_cases h : a < 1
  · have h' : a ∈ Ioo (-1:ℝ) 1 := ⟨(ht y).1.trans ha,h⟩
    have hh := strict (ht y) h' ha
    rw [he] at hh
    filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds hh)] with x hx
    exact (strict.lt_iff_lt (ht x) h').mp (by rw [he]; exact hx)
  exact Eventually.of_forall (fun x => lt_of_lt_of_le (ht x).2 (not_lt.mp h))

def speed (T w : ℝ → ℝ) (k y : ℝ) := k^2*w y/(2*R (T y))

structure Field (w : ℝ → ℝ) (k : ℝ) where
  T : ℝ → ℝ
  inside : ∀ y, T y ∈ Ioo (-1:ℝ) 1
  cont : Continuous T
  moving : ∀ y, HasDerivAt T (speed T w k y) y

lemma primitive_Iic {w : ℝ → ℝ} (hw : Continuous w) (hi : Integrable w) (y : ℝ) :
    HasDerivAt (fun t => ∫ x in Iic t, w x) (w y) y := by
  have he : (fun t => ∫ x in Iic t, w x) =
      fun t => (∫ x in (0:ℝ)..t, w x) + (∫ x in Iic 0, w x) := by
    funext t
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
    hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).add_const _

lemma field_exists {w : ℝ → ℝ} {k V : ℝ} (hw : Continuous w) (hi : Integrable w)
    (hn : ∀ y, 0 ≤ w y) (ha : (∫ y, w y) ≤ V) (hk : k^2*V < π) :
    Nonempty (Field w k) := by
  let z := fun y => k^2*(∫ x in Iic y, w x)+(π-k^2*V)/2
  have hz (y : ℝ) : z y ∈ Ioo 0 π := by
    have h₀ : 0 ≤ ∫ x in Iic y, w x := integral_nonneg hn
    have h₁ := (setIntegral_le_integral hi (Eventually.of_forall hn) (s:=Iic y)).trans ha
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) h₀) (by linarith),
      by unfold z; linarith only [hk,mul_le_mul_of_nonneg_left h₁ (sq_nonneg k)]⟩
  have hd (y : ℝ) : HasDerivAt z (k^2*w y) y :=
    ((primitive_Iic hw hi y).const_mul _).add_const _
  choose T ht he using fun y => into_disk (hz y)
  have hc := lift_cont (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt) ht he
  refine ⟨T,ht,hc,fun y => ?_⟩
  exact HasDerivAt.of_comp_left hc.continuousAt (deriv_primitive _) (hd y)
    (mul_pos (by norm_num) (R_pos (ht y))).ne' (Eventually.of_forall he)

end FlatContainers.Phase.Scalar
