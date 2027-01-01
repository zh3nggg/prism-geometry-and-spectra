import Gpt.FlatDomainFKIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

/-!
A quantitative decrease of the first radial moment. If the function
exceeds δ outside the unit disk, reflect it towards a zero in a smaller
disk. The gain is uniform in the locations of the two points.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric EuclideanGeometry
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {a b x y : ℂ} {f g : ℂ → ℝ} {L : ℝ≥0}

variable {δ ρ R : ℝ}

def weighted (f : ℂ → ℝ) (x : ℂ) := ‖x‖ * f x

def saved (a b : ℂ) (f : ℂ → ℝ) (x : ℂ) :=
  pair a b (weighted f) x - pair a b (weighted (polar a b f)) x

lemma swap_saved (a b x : ℂ) (f : ℂ → ℝ) :
    saved a b f (mirror a b x) = saved a b f x := by
  unfold saved pair
  rw [mirror_mirror,add_comm,add_comm (weighted (polar a b f) (mirror a b x))]

lemma near_saved (f : ℂ → ℝ) (hx : dist x a ≤ dist x b)
    (hy : f x ≤ f (mirror a b x)) :
    saved a b f x = (‖mirror a b x‖ - ‖x‖)*(f (mirror a b x) - f x) := by
  unfold saved pair weighted
  rw [polar_near f hx,polar_far f (x := mirror a b x) (by simpa using hx),mirror_mirror,
    max_eq_right hy,min_eq_right hy]
  ring

lemma near_gain (hab : ‖a‖ ≤ ‖b‖) (f : ℂ → ℝ) (hx : dist x a ≤ dist x b) :
    0 ≤ saved a b f x := by
  rcases le_total (f x) (f (mirror a b x)) with h|h
  · rw [near_saved f hx h]
    exact mul_nonneg (sub_nonneg.mpr (near hab hx)) (sub_nonneg.mpr h)
  · unfold saved pair weighted
    rw [polar_near f hx,polar_far f (x := mirror a b x) (by simpa using hx),mirror_mirror,
      max_eq_left h,min_eq_left h,sub_self]

lemma gain (hab : ‖a‖ ≤ ‖b‖) (f : ℂ → ℝ) (x : ℂ) : 0 ≤ saved a b f x := by
  rcases le_total (dist x a) (dist x b) with h|h
  · exact near_gain hab f h
  · rw [← swap_saved a b x]
    exact near_gain hab f (by simpa using h)

lemma strict_gain (h : Profile L R f) (ha : ‖a‖ < 0.9999) (hb : 1 ≤ ‖b‖)
    (hδ : 0 < δ) (hf : f a = 0) (hg : δ < f b)
    (hr : ρ ≤ 0.00001) (hk : (L:ℝ)*ρ ≤ δ/4) (hx : x ∈ ball a ρ) :
    0.00004 * δ ≤ saved a b f x := by
  have hd : dist x a < ρ := hx
  have hd' : dist (mirror a b x) b < ρ := by simpa using hd
  have H (z w : ℂ) : ‖z‖ ≤ ‖w‖ + dist z w := by
    simpa [add_comm] using dist_triangle z w 0
  have hs : dist x a ≤ dist x b := by linarith [H x a,H b x,dist_comm x b]
  have hi : 0.00008 ≤ ‖mirror a b x‖ - ‖x‖ := by
    linarith [H x a,H b (mirror a b x),dist_comm b (mirror a b x)]
  have he (z w : ℂ) (hz : dist z w < ρ) : |f z - f w| ≤ δ/4 := by
    rw [← Real.dist_eq]
    exact ((h.lip.dist_le_mul z w).trans (mul_le_mul_of_nonneg_left hz.le L.coe_nonneg)).trans hk
  have hj : δ/2 ≤ f (mirror a b x) - f x := by
    linarith [(abs_le.mp (he x a hd)).2,(abs_le.mp (he _ _ hd')).1]
  rw [near_saved f hs (by linarith)]
  linarith [mul_le_mul hi hj (by positivity) (by linarith)]

def radius (L : ℝ≥0) (δ : ℝ) := min 0.00001 (δ/(4*((L:ℝ)+1)))
def budget (L : ℝ≥0) (δ : ℝ) := (radius L δ)^2 * Real.pi * (0.00004*δ)

lemma radius_pos (L : ℝ≥0) (hδ : 0 < δ) : 0 < radius L δ := by
  unfold radius
  positivity

lemma budget_pos (L : ℝ≥0) (hδ : 0 < δ) : 0 < budget L δ := by
  have hr := radius_pos L hδ
  unfold budget
  positivity

lemma ball_area (a : ℂ) (hr : 0 ≤ ρ) : volume.real (ball a ρ) = ρ^2 * Real.pi := by
  rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.coe_toReal,NNReal.coe_real_pi]

lemma inside_zero (h : Profile L R f) (hv : area f ≤ 3.14) :
    ∃ a : ℂ, ‖a‖ < 0.9999 ∧ f a = 0 := by
  by_contra! hh
  have hs : ball (0:ℂ) 0.9999 ⊆ region f := by
    intro x hx
    exact (h.sign x).lt_of_ne (Ne.symm (hh x (by simpa using hx)))
  have he := (measureReal_mono hs h.region_finite).trans hv
  rw [ball_area _ (by norm_num)] at he
  linarith [Real.pi_gt_d4]

theorem decrease (h : Profile L R f) (ha : ‖a‖ < 0.9999) (hb : 1 ≤ ‖b‖)
    (hδ : 0 < δ) (hf : f a = 0) (hg : δ < f b) :
    budget L δ ≤ 2 * moment f - 2 * moment (polar a b f) := by
  have hr := radius_pos L hδ
  have hab : ‖a‖ ≤ ‖b‖ := by linarith
  have hi := pair_integrable a b h.moment_i
  have hi' := pair_integrable a b (h.moved hab).moment_i
  let S := ball a (radius L δ)
  have hc : Integrable (S.indicator (fun _ => 0.00004*δ)) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_ne_top)
  have hk : (L:ℝ)*radius L δ ≤ δ/4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*((L:ℝ)+1))).mp
      (show radius L δ ≤ δ/(4*((L:ℝ)+1)) from min_le_right _ _)
    linarith
  have hh : S.indicator (fun _ => 0.00004*δ) ≤ saved a b f := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact strict_gain h ha hb hδ hf hg (min_le_left _ _) hk hx
    · rw [indicator_of_notMem hx]
      exact gain hab f x
  have hm := integral_mono hc (hi.sub hi') hh
  simp only [Pi.sub_apply] at hm
  rw [integral_indicator_const _ measurableSet_ball,smul_eq_mul,ball_area _ hr.le,
    integral_sub hi hi',pair_integral a b h.moment_i,
    pair_integral a b (h.moved hab).moment_i] at hm
  exact hm

end FlatContainers.Disk
#print axioms FlatContainers.Disk.decrease
