import Gpt.FlatDomainFKPicone
import Gpt.FlatDomainFKNearly
import Gpt.FlatDomainSobLipschitz

/-!
The disk lower bound reaches nonnegative Lipschitz tests by a smooth,
support-preserving approximation. Near minimization and truncation
then remove the disk condition, keeping only the area of the test.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric Sob
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {x : ℂ} {f g : ℂ → ℝ} {s : ℝ}

variable {R : ℝ} {L : ℝ≥0}

lemma by_coordinates (h : Profile L R f) :
    energy f = (∫ x, (D 1 f x)^2) + ∫ x, (D Complex.I f x)^2 := by
  have he (x : ℂ) : density f x = (D 1 f x)^2 + (D Complex.I f x)^2 := dual_norm _
  have hi (e : ℂ) (hh : ∀ x, (D e f x)^2 ≤ density f x) :
      Integrable (fun x => D e f x ^ 2) := by
    have hc : Continuous (fun T : ℂ →L[ℝ] ℝ => T e) := continuous_id'.clm_apply continuous_const
    have hm : Measurable (D e f) := hc.measurable.comp (measurable_fderiv ℝ f)
    refine h.gradient_i.mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hh x
  have h1 := hi 1 (fun x => by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _))
  have h2 := hi Complex.I (fun x => by rw [he]; exact le_add_of_nonneg_left (sq_nonneg _))
  rw [energy,← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall he)

lemma sq_limit {C : ℝ} {F : ℕ → ℂ → ℝ}
    (hc : ∀ m, Continuous (F m)) (hb : ∀ m x, |F m x| ≤ C)
    (hs : ∀ m, tsupport (F m) ⊆ ball (0:ℂ) 1)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun m => F m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => ∫ x, F m x^2) atTop (𝓝 (∫ x, f x^2)) := by
  have hi : Integrable ((ball (0:ℂ) 1).indicator (fun _ => C^2)) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_ne_top)
  apply tendsto_integral_of_dominated_convergence _
    (fun m => ((hc m).pow 2).aestronglyMeasurable) hi
  · intro m
    filter_upwards with x
    change ‖F m x ^ 2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ ball (0:ℂ) 1
    · rw [indicator_of_mem hx,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb _ _) _
    · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport (F m) from fun he => hx (hs m he))]
      norm_num
  · filter_upwards [hl] with x hx
    exact hx.pow 2

theorem disk (h : Profile L R f) (hs : region f ⊆ ball (0:ℂ) 1) :
    5.782*mass f ≤ energy f := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from h.compact).exists_bound_of_continuousOn h.lip.continuous.continuousOn
  have hb : ∀ x, |f x| ≤ max B 0 := by
    intro x
    by_cases hx : x ∈ tsupport f
    · rw [← Real.norm_eq_abs]
      exact (hB x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]
      exact le_max_right _ _
  let e : Fin 2 → ℂ := ![1,Complex.I]
  obtain ⟨q⟩ := Mollify.exists_scheme volume e h.lip h.sign hb
    (show (univ : Set ℂ) ∩ region f ⊆ ball (0:ℂ) 1 from inter_subset_right.trans hs)
  have hk (m) : tsupport (q.F m) ⊆ ball (0:ℂ) 1 := fun _ hx => q.keep m ⟨trivial,hx⟩
  have hc (m) : HasCompactSupport (q.F m) :=
    (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
      ((hk m).trans ball_subset_closedBall)
  have hmass := sq_limit (fun m => (q.smooth m).continuous) q.bound hk q.value
  have hd (i : Fin 2) :
      Tendsto (fun m => ∫ x, D (e i) (q.F m) x^2) atTop (𝓝 (∫ x, D (e i) f x^2)) :=
    sq_limit (fun m => continuous_D (q.smooth m) _) (fun m => q.slope m i)
      (fun m => (tsupport_fderiv_apply_subset ℝ _).trans (hk m)) (q.derivative i)
  rw [by_coordinates h]
  exact le_of_tendsto_of_tendsto' (hmass.const_mul _) ((hd 0).add (hd 1))
    (fun m => Radial.picone (q.smooth m) (hc m) (hk m))

theorem plane (h : Profile L R f) (hv : area f ≤ 3.14) : 5.782*mass f ≤ energy f := by
  have he (δ : ℝ) (hδ : 0 < δ) :
      5.782*mass f ≤ energy f + 5.782*(2*δ*(area f + mass f)) := by
    obtain ⟨g,hg,ha,hm,hq,hl⟩ := nearly h hv hδ
    have hs : region (cap δ g) ⊆ ball (0:ℂ) 1 := by
      intro x hx
      rw [mem_ball,dist_zero_right]
      by_contra! h1
      have hh : cap δ g x = 0 := max_eq_right (sub_nonpos.mpr (hl x h1))
      exact (show 0 < cap δ g x from hx).ne hh.symm
    rw [← ha,← hm,← hq]
    linarith [disk (cap_profile hg hδ.le) hs,cap_mass hg hδ.le,cap_energy hg hδ.le]
  have hl := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).mul_const
    (area f + mass f)).const_mul 5.782 |>.const_add (energy f)
  rw [mul_zero,zero_mul,mul_zero,add_zero] at hl
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hl (fun m => he _ (by positivity))

end FlatContainers.Disk
#print axioms FlatContainers.Disk.disk
#print axioms FlatContainers.Disk.plane
