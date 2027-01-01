import Gpt.FlatDomainFKPolar
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
The squared derivative norms are preserved in pairs, including at a
tie in the two values. Where differentiability holds the derivatives
of two touching functions agree. The bisector itself has zero area.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric EuclideanGeometry
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {a b x y : ℂ} {f g : ℂ → ℝ} {L : ℝ≥0}

def density (f : ℂ → ℝ) (x : ℂ) := ‖fderiv ℝ f x‖^2

lemma touch (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : ∀ᶠ z in 𝓝 x, f z ≤ g z) (he : f x = g x) :
    fderiv ℝ f x = fderiv ℝ g x := by
  have hm : IsLocalMin (fun z => g z - f z) x := by
    filter_upwards [h] with z hz
    exact (sub_nonpos.mpr he.ge).trans (sub_nonneg.mpr hz)
  have hz : fderiv ℝ (g - f) x = 0 := hm.fderiv_eq_zero
  rw [(hg.hasFDerivAt.sub hf.hasFDerivAt).fderiv] at hz
  exact (sub_eq_zero.mp hz).symm

lemma same_jet (hx : dist x a < dist x b)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ (polar a b f) x)
    (he : f (mirror a b x) ≤ f x) : density (polar a b f) x = density f x := by
  have hr : ∀ᶠ z in 𝓝 x, f z ≤ polar a b f z := by
    filter_upwards [(isOpen_lt (continuous_id'.dist continuous_const)
      (continuous_id'.dist continuous_const)).mem_nhds hx] with z hz
    change dist z a < dist z b at hz
    rw [polar_near f hz.le]
    exact le_max_left _ _
  rw [density,density,touch hf hg hr (by rw [polar_near f hx.le,max_eq_left he])]

lemma small_jet (hx : dist x b < dist x a)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ (polar a b f) x)
    (he : f x ≤ f (mirror a b x)) : density (polar a b f) x = density f x := by
  have hr : ∀ᶠ z in 𝓝 x, polar a b f z ≤ f z := by
    filter_upwards [(isOpen_lt (continuous_id'.dist continuous_const)
      (continuous_id'.dist continuous_const)).mem_nhds hx] with z hz
    change dist z b < dist z a at hz
    rw [polar_far f hz.le]
    exact min_le_left _ _
  rw [density,density,touch hg hf hr (by rw [polar_far f hx.le,min_eq_left he])]

lemma bigger_jet (hx : dist x a < dist x b)
    (hf : DifferentiableAt ℝ f (mirror a b x)) (hg : DifferentiableAt ℝ (polar a b f) x)
    (he : f x ≤ f (mirror a b x)) :
    density (polar a b f) x = density f (mirror a b x) := by
  have hr : ∀ᶠ z in 𝓝 x, (f ∘ mirror a b) z ≤ polar a b f z := by
    filter_upwards [(isOpen_lt (continuous_id'.dist continuous_const)
      (continuous_id'.dist continuous_const)).mem_nhds hx] with z hz
    change dist z a < dist z b at hz
    rw [polar_near f hz.le]
    exact le_max_right _ _
  have hd := hf.comp x (mirror_deriv a b x).differentiableAt
  have hh := touch hd hg hr (by rw [polar_near f hx.le,max_eq_right he]; rfl)
  rw [density,density,← hh,grad_mirror hf]

lemma smaller_jet (hx : dist x b < dist x a)
    (hf : DifferentiableAt ℝ f (mirror a b x)) (hg : DifferentiableAt ℝ (polar a b f) x)
    (he : f (mirror a b x) ≤ f x) :
    density (polar a b f) x = density f (mirror a b x) := by
  have hr : ∀ᶠ z in 𝓝 x, polar a b f z ≤ (f ∘ mirror a b) z := by
    filter_upwards [(isOpen_lt (continuous_id'.dist continuous_const)
      (continuous_id'.dist continuous_const)).mem_nhds hx] with z hz
    change dist z b < dist z a at hz
    rw [polar_far f hz.le]
    exact min_le_right _ _
  have hd := hf.comp x (mirror_deriv a b x).differentiableAt
  have hh := touch hg hd hr (by rw [polar_far f hx.le,min_eq_right he]; rfl)
  rw [density,density,hh,grad_mirror hf]

lemma pair_density (hx : dist x a < dist x b)
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f (mirror a b x))
    (hg : DifferentiableAt ℝ (polar a b f) x)
    (hg' : DifferentiableAt ℝ (polar a b f) (mirror a b x)) :
    density (polar a b f) x + density (polar a b f) (mirror a b x) =
      density f x + density f (mirror a b x) := by
  have hy : dist (mirror a b x) b < dist (mirror a b x) a := by simpa using hx
  rcases le_total (f (mirror a b x)) (f x) with h|h
  · rw [same_jet hx hf hg h,small_jet hy hf' hg' (by simpa using h)]
  · rw [bigger_jet hx hf' hg h,smaller_jet hy (by simpa using hf) hg' (by simpa using h),
      mirror_mirror,add_comm]

theorem density_ae (hab : a ≠ b) (hf : LipschitzWith L f) :
    ∀ᵐ x ∂volume, density (polar a b f) x + density (polar a b f) (mirror a b x) =
      density f x + density f (mirror a b x) := by
  have hh := hf.ae_differentiableAt (μ := volume)
  have hk := (polar_lip a b hf).ae_differentiableAt (μ := volume)
  have hv := (mirror_volume a b).quasiMeasurePreserving
  filter_upwards [mirror_ae hab,hh,hv.ae hh,hk,hv.ae hk] with x hx h1 h2 h3 h4
  rcases lt_or_gt_of_ne hx with h|h
  · exact pair_density h h1 h2 h3 h4
  · have hy : dist (mirror a b x) a < dist (mirror a b x) b := by simpa using h
    have hh' := pair_density hy h2 (by simpa using h1) h4 (by simpa using h3)
    rw [mirror_mirror,add_comm,add_comm (density f (mirror a b x))] at hh'
    exact hh'

end FlatContainers.Disk
#print axioms FlatContainers.Disk.density_ae
