import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
Length coordinates on any open set of finite length. In a neighborhood
of each interior point the cumulative length is a translation. This
avoids an enumeration of the connected components of a vertical slice.
-/
noncomputable section
namespace FlatContainers.Line
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {V : Set ℝ} {a b x : ℝ} {f : ℝ → ℂ}

def arc (V : Set ℝ) (x : ℝ) := volume.real (V ∩ Iic x)
def rate (V : Set ℝ) := π / volume.real V
def angle (V : Set ℝ) (x : ℝ) := rate V * arc V x

lemma arc_diff (hv : volume V ≠ ⊤) (hab : a ≤ b) (hi : Ioc a b ⊆ V) :
    arc V b = arc V a + (b-a) := by
  have he : V ∩ Iic b = (V ∩ Iic a) ∪ Ioc a b := by
    ext x
    constructor
    · rintro ⟨hx,hb⟩
      rcases le_or_gt x a with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨h,hb⟩
    · rintro (⟨hx,ha⟩|h)
      · exact ⟨hx,ha.trans hab⟩
      · exact ⟨hi h,h.2⟩
  have hd : Disjoint (V ∩ Iic a) (Ioc a b) :=
    disjoint_left.mpr fun x hx hy => hy.1.not_ge hx.2
  unfold arc
  rw [he,measureReal_union hd measurableSet_Ioc
    (measure_ne_top_of_subset inter_subset_left hv) (measure_ne_top_of_subset hi hv),
    volume_real_Ioc_of_le hab]

lemma interior (ho : IsOpen V) (hx : x ∈ V) :
    ∃ r : ℝ, 0 < r ∧ Icc (x-r) (x+r) ⊆ V := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  rw [Real.ball_eq_Ioo] at h
  exact ⟨r/2,by positivity,fun y hy => h ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

lemma arc_range (ho : IsOpen V) (hv : volume V ≠ ⊤) (hx : x ∈ V) :
    0 < arc V x ∧ arc V x < volume.real V := by
  obtain ⟨r,hr,h⟩ := interior ho hx
  have hl := arc_diff hv (show x-r ≤ x by linarith)
    (fun y hy => h ⟨hy.1.le,by linarith [hy.2]⟩)
  have hh := arc_diff hv (show x ≤ x+r by linarith)
    (fun y hy => h ⟨by linarith [hy.1],hy.2⟩)
  have h0 : 0 ≤ arc V (x-r) := measureReal_nonneg
  have h1 : arc V (x+r) ≤ volume.real V := measureReal_mono inter_subset_left hv
  constructor <;> linarith

lemma arc_translate (ho : IsOpen V) (hv : volume V ≠ ⊤) (hx : x ∈ V) :
    arc V =ᶠ[𝓝 x] fun y => arc V x + (y-x) := by
  obtain ⟨r,hr,h⟩ := interior ho hx
  filter_upwards [Ioo_mem_nhds (show x-r < x by linarith) (show x < x+r by linarith)] with y hy
  rcases le_total x y with hxy|hyx
  · exact arc_diff hv hxy (fun z hz => h ⟨by linarith [hz.1],hz.2.trans hy.2.le⟩)
  · have hh := arc_diff hv hyx (fun z hz => h ⟨hy.1.le.trans hz.1.le,by linarith [hz.2]⟩)
    linarith

lemma positive (ho : IsOpen V) (hv : volume V ≠ ⊤) (hx : x ∈ V) :
    0 < Real.sin (angle V x) := by
  obtain ⟨h0,h1⟩ := arc_range ho hv hx
  have h := h0.trans h1
  unfold angle rate
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_mul_eq_mul_div,div_lt_iff₀ h]
  exact mul_lt_mul_of_pos_left h1 pi_pos

lemma arc_deriv (ho : IsOpen V) (hv : volume V ≠ ⊤) (hx : x ∈ V) :
    HasDerivAt (arc V) 1 x :=
  (((hasDerivAt_id' x).sub_const x).const_add _).congr_of_eventuallyEq
    (arc_translate ho hv hx)

lemma arc_diffable (ho : IsOpen V) (hv : volume V ≠ ⊤) (hx : x ∈ V) :
    ContDiffAt ℝ ∞ (arc V) x := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (arc_translate ho hv hx)
  fun_prop

end FlatContainers.Line
#print axioms FlatContainers.Line.arc_translate
#print axioms FlatContainers.Line.positive
