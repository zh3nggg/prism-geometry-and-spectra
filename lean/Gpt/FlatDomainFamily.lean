import Gpt.FlatDomainPartition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
A family of sections in reciprocal-length coordinates. We choose a
positive representative of its width u on (0,B]. Total mass is ∫u²ds,
physical period is ∫u ds, with no regularity or boundedness of u assumed.
-/
noncomputable section
namespace FlatContainers.Sections
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

structure Family where
  B : ℝ
  B_pos : 0 < B
  u : ℝ → ℝ
  measurable : Measurable u
  positive : ∀ s ∈ Ioc 0 B, 0 < u s
  square : IntegrableOn (fun s => u s ^ 2) (Icc 0 B)
  total : (∫ s in Ioc 0 B, u s ^ 2) = 1

namespace Family
variable (f : Family) {a b : ℝ} {N : ℕ}

def length := ∫ s in Ioc 0 f.B, f.u s

def base : Measure ℝ := volume.restrict (Ioc 0 f.B)

def occupied := f.base.withDensity fun s => ENNReal.ofReal (f.u s ^ 2)

instance : IsFiniteMeasure f.base := by unfold base; infer_instance

lemma sq_integrable : Integrable (fun s => f.u s^2) f.base :=
  f.square.mono_set Ioc_subset_Icc_self

instance : IsFiniteMeasure f.occupied :=
  isFiniteMeasure_withDensity_ofReal f.sq_integrable.hasFiniteIntegral

lemma integrable : Integrable f.u f.base := by
  apply (f.sq_integrable.add (integrable_const 1)).mono' f.measurable.aestronglyMeasurable
  filter_upwards with s
  rw [Real.norm_eq_abs,Pi.add_apply]
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (f.u s + 1/2)],
    by linarith only [sq_nonneg (f.u s - 1/2)]⟩

lemma occupied_eval {E : Set ℝ} (he : MeasurableSet E) :
    f.occupied.real E = ∫ s in E, f.u s^2 ∂f.base := by
  have hm : Measurable (fun s => ENNReal.ofReal (f.u s ^ 2)) :=
    (f.measurable.pow_const 2).ennreal_ofReal
  rw [occupied,withDensity_real_apply_eq_integral hm.aemeasurable
    (Eventually.of_forall fun _ _ => ENNReal.ofReal_lt_top) he.nullMeasurableSet]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

lemma occupied_univ : f.occupied.real univ = 1 := by
  rw [f.occupied_eval MeasurableSet.univ,setIntegral_univ]
  exact f.total

lemma occupied_arc (ha : 0 ≤ a) (hb : b ≤ f.B) :
    f.occupied.real (Ioc a b) = ∫ s in Ioc a b, f.u s ^ 2 := by
  rw [f.occupied_eval measurableSet_Ioc,base,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb)]

lemma occupied_pos (ha : 0 ≤ a) (hb : b ≤ f.B) (hab : a < b) :
    0 < f.occupied.real (Ioc a b) := by
  rw [f.occupied_arc ha hb]
  have hi := f.square.mono_set ((Ioc_subset_Ioc ha hb).trans Ioc_subset_Icc_self)
  rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi]
  rw [Measure.restrict_apply' measurableSet_Ioc]
  have hs : Ioc a b ⊆ Function.support (fun s => f.u s ^ 2) :=
    fun s hs => pow_ne_zero 2 (f.positive s (Ioc_subset_Ioc ha hb hs)).ne'
  rw [inter_eq_right.mpr hs,Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

lemma integral_occupied (v : ℝ → ℝ) :
    (∫ s, v s ∂f.occupied) = ∫ s, f.u s^2 * v s ∂f.base := by
  have hm : Measurable (fun s => ENNReal.ofReal (f.u s ^ 2)) :=
    (f.measurable.pow_const 2).ennreal_ofReal
  rw [occupied,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

lemma continuous_integrable {v : ℝ → ℝ} (hv : Continuous v) :
    Integrable v f.base ∧ Integrable v f.occupied ∧
      Integrable (fun s => f.u s^2 * v s) f.base := by
  have he : ∀ᵐ s ∂f.base, s ∈ Icc 0 f.B :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) f.B)).exists_bound_of_continuousOn hv.continuousOn
  have ha : f.occupied ≪ f.base := withDensity_absolutelyContinuous _ _
  refine ⟨(integrable_const C).mono' hv.aestronglyMeasurable
    (he.mono fun s hs => hC s hs),
    (integrable_const C).mono' hv.aestronglyMeasurable
      (he.filter_mono ha.ae_le |>.mono fun s hs => hC s hs),?_⟩
  apply (f.sq_integrable.mul_const C).mono'
    ((f.measurable.pow_const 2).mul hv.measurable).aestronglyMeasurable
  filter_upwards [he] with s hs
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC s hs) (sq_nonneg _)

lemma mass_lt (p : Partition f.B N) {t : ℝ} (ht : 0 < t) :
    mass f.occupied p.δ t < 1 := by
  have hm : {s | p.δ s < t} ∈ 𝓝 (0:ℝ) :=
    p.continuous.continuousAt (gt_mem_nhds (show p.δ 0 < t by rwa [p.zero]))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hm
  let b := min (ε/2) f.B
  have hpos : 0 < b := lt_min (half_pos hε) f.B_pos
  have hp := f.occupied_pos le_rfl (min_le_right _ _) hpos
  have hd : Disjoint {s | t ≤ p.δ s} (Ioc 0 b) := by
    refine disjoint_left.mpr fun s hs h => ?_
    have hl : s ≤ ε/2 := h.2.trans (min_le_left _ _)
    have hh : p.δ s < t := hb (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos h.1]
      linarith only [hl,hε])
    exact hh.not_ge hs
  have hu := measureReal_mono (μ := f.occupied)
    (subset_univ ({s | t ≤ p.δ s} ∪ Ioc 0 b))
  rw [measureReal_union hd measurableSet_Ioc,f.occupied_univ] at hu
  unfold mass
  linarith only [hp,hu]

end Family
end FlatContainers.Sections
