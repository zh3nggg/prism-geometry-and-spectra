import Gpt.FlatDomainFKJet
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
A polarization preserves area of the positivity set, mass, and Dirichlet
energy. Calculations use full-plane integrals of the paired values.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric EuclideanGeometry
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {a b x y : ℂ} {f g : ℂ → ℝ} {L : ℝ≥0}

variable {R : ℝ}

def mass (f : ℂ → ℝ) := ∫ x, f x ^ 2
def energy (f : ℂ → ℝ) := ∫ x, density f x
def moment (f : ℂ → ℝ) := ∫ x, ‖x‖ * f x
def region (f : ℂ → ℝ) := {x | 0 < f x}
def area (f : ℂ → ℝ) := volume.real (region f)

structure Profile (L : ℝ≥0) (R : ℝ) (f : ℂ → ℝ) : Prop where
  lip : LipschitzWith L f
  sign : ∀ x, 0 ≤ f x
  vanish : ∀ x, R < ‖x‖ → f x = 0

def pair (a b : ℂ) (F : ℂ → ℝ) (x : ℂ) := F x + F (mirror a b x)

lemma pair_integrable (a b : ℂ) (hf : Integrable f) : Integrable (pair a b f) :=
  hf.add ((mirror_volume a b).integrable_comp_of_integrable hf)

lemma pair_integral (a b : ℂ) (hf : Integrable f) :
    (∫ x, pair a b f x) = 2 * ∫ x, f x := by
  have he : MeasurableEmbedding (mirror a b) :=
    (mirror a b).isometry.isClosedEmbedding.measurableEmbedding
  have hi : Integrable (fun x => f (mirror a b x)) :=
    (mirror_volume a b).integrable_comp_of_integrable hf
  unfold pair
  rw [integral_add hf hi,
    (mirror_volume a b).integral_comp he,two_mul]

lemma compare (a b : ℂ) (hf : Integrable f) (hg : Integrable g)
    (h : ∀ᵐ x ∂volume, pair a b f x = pair a b g x) :
    (∫ x, f x) = ∫ x, g x := by
  have hh : (∫ x, pair a b f x) = ∫ x, pair a b g x := integral_congr_ae h
  rw [pair_integral a b hf,pair_integral a b hg] at hh
  linarith

namespace Profile
variable (h : Profile L R f)
include h

lemma compact : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℂ) R) ?_
  intro x hx
  exact h.vanish x (by simpa using hx)

lemma moved (hab : ‖a‖ ≤ ‖b‖) : Profile L R (polar a b f) :=
  ⟨polar_lip _ _ h.lip,polar_positive h.sign _ _,polar_zero hab h.sign h.vanish⟩

lemma region_open : IsOpen (region f) := isOpen_lt continuous_const h.lip.continuous

lemma region_finite : volume (region f) ≠ ⊤ :=
  measure_ne_top_of_subset (fun x hx => subset_tsupport f
    (show f x ≠ 0 from (show 0 < f x from hx).ne')) h.compact.measure_lt_top.ne

lemma mass_i : Integrable (fun x => f x ^ 2) := by
  simp_rw [sq]
  exact (h.lip.continuous.mul h.lip.continuous).integrable_of_hasCompactSupport h.compact.mul_right

lemma moment_i : Integrable (fun x => ‖x‖ * f x) :=
  (continuous_norm.mul h.lip.continuous).integrable_of_hasCompactSupport h.compact.mul_left

lemma gradient_i : Integrable (density f) := by
  have hi : Integrable ((tsupport f).indicator (fun _ => (L:ℝ)^2)) :=
    (integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
      (integrableOn_const h.compact.measure_lt_top.ne)
  refine hi.mono' ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [density,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ h.lip) _
  · have hh : x ∉ tsupport (fderiv ℝ f) := fun h' => hx (tsupport_fderiv_subset ℝ h')
    rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hh]
    norm_num

theorem polar_mass (hab : ‖a‖ ≤ ‖b‖) : mass (polar a b f) = mass f :=
  compare a b (h.moved hab).mass_i h.mass_i
    (Eventually.of_forall fun x => polar_pair a b x f (fun t => t^2))

theorem polar_energy (hab : ‖a‖ < ‖b‖) : energy (polar a b f) = energy f :=
  compare a b (h.moved hab.le).gradient_i h.gradient_i
    (density_ae (fun he => hab.ne (congrArg norm he)) h.lip)

lemma occupied_i : Integrable ((region f).indicator (fun _ => (1:ℝ))) :=
  (integrable_indicator_iff h.region_open.measurableSet).mpr (integrableOn_const h.region_finite)

theorem polar_area (hab : ‖a‖ ≤ ‖b‖) : area (polar a b f) = area f := by
  unfold area
  rw [← integral_indicator_one (h.moved hab).region_open.measurableSet,
    ← integral_indicator_one h.region_open.measurableSet]
  apply compare a b (h.moved hab).occupied_i h.occupied_i
  filter_upwards with x
  have hh (g : ℂ → ℝ) (y : ℂ) :
      (region g).indicator (fun _ => (1:ℝ)) y = if 0 < g y then 1 else 0 := by
    by_cases h : 0 < g y
    · exact (indicator_of_mem (show y ∈ region g from h) _).trans (ite_eq_left h).symm
    · exact (indicator_of_notMem (show y ∉ region g from h) _).trans (ite_eq_right h).symm
  unfold pair
  simp_rw [hh]
  exact polar_pair a b x f (fun t => if 0 < t then (1:ℝ) else 0)

end Profile
end FlatContainers.Disk
#print axioms FlatContainers.Disk.Profile.polar_mass
#print axioms FlatContainers.Disk.Profile.polar_energy
#print axioms FlatContainers.Disk.Profile.polar_area
