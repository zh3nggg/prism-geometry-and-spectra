import Gpt.FlatDomainWideBalance
import Gpt.FlatDomainWidePositive
import Gpt.FlatDomainFKFirst

/-!
Applying the smooth one-sided truncation to the first-level estimate.
A nodal set can be empty, irregular or arbitrarily small.
-/
noncomputable section
namespace FlatContainers.PlaneCore.Positive
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {f g : Point → ℝ} {d : ℝ}

def node (f : Point → ℝ) := {x | 0 < f x}

lemma nodal_subset (hf : regular U f) : node f ⊆ U := by
  intro x hx
  exact hf.2.2 (subset_tsupport f (show f x ≠ 0 from (show 0 < f x from hx).ne'))

lemma nodal_regular (h : Regular U) (hf : regular U f) : Regular (node f) :=
  h.subset (nodal_subset hf) (isOpen_lt continuous_const hf.1.continuous)

lemma first_core (h : Regular U) (hf : regular U f) :
    18.15 * mass volume f ≤ area U * kinetic volume axes f := by
  let w : PlaneCore.core U := ⟨f,hf⟩
  have hh : 18.15 * ‖(frame volume axes U).view w‖^2 ≤
      area U * ‖(Sob.smooth volume axes U).gradient ((frame volume axes U).view w)‖^2 :=
    fk Dirichlet.first h (Sob.incl ((frame volume axes U).view w))
  rw [frame_mass,frame_cost] at hh
  exact hh

lemma inside (hd : 0 < d) (hf : regular U f) :
    regular (node f) (ramp d ∘ f) := by
  have hs : tsupport (ramp d ∘ f) ⊆ tsupport f :=
    tsupport_comp_subset (dead hd hd.le) f
  refine ⟨(smooth d).comp hf.1,hf.2.1.of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  have hh : tsupport (ramp d ∘ f) ⊆ {x | d ≤ f x} := by
    refine closure_minimal ?_ (isClosed_le continuous_const hf.1.continuous)
    intro x hx
    exact le_of_not_gt (fun h => hx (dead hd h.le))
  exact fun _ hx => hd.trans_le (hh hx)

lemma density_change (hf : regular U f) (d : ℝ) (x : Point) :
    density axes (ramp d ∘ f) x = slope d (f x) ^ 2 * density axes f x := by
  have he := (derivative d (f x)).comp_hasFDerivAt x
    (hf.1.differentiable (by simp) x).hasFDerivAt
  unfold density
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Sob.D,Sob.D,he.fderiv,← mul_pow]
  rfl

lemma int_power (h : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) volume :=
  (h.pow 2).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset (g:=fun t : ℝ => t^2) (by simp) _))

lemma int_density (hf : regular U f) : Integrable (density axes f) volume := by
  apply integrable_finsetSum
  intro i _
  exact int_power (continuous_D hf.1 _) (support_D hf.2.1 _)

lemma nonneg (f : Point → ℝ) (x : Point) : 0 ≤ density axes f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def budget (f : Point → ℝ) := ∫ x in node f, density axes f x

lemma kinetic_bound (h : Regular U) (hf : regular U f) (hd : 0 < d) :
    kinetic volume axes (ramp d ∘ f) ≤ budget f := by
  have hs : ∫ x in node f, density axes (ramp d ∘ f) x =
      ∫ x, density axes (ramp d ∘ f) x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro x hx
    have hh : f x ≤ d := (le_of_not_gt hx).trans hd.le
    rw [density_change hf,flat hd hh]
    norm_num
  rw [kinetic,← hs,budget]
  apply setIntegral_mono_on (int_density (inside hd hf)).integrableOn
    (int_density hf).integrableOn (nodal_regular h hf).opens.measurableSet
  intro x _
  rw [density_change hf]
  have hs := limits d (f x)
  exact mul_le_of_le_one_left (nonneg _ _) (by nlinarith only [hs.1,hs.2])

lemma error (hf : regular U f) (hd : 0 < d) :
    part f ≤ mass volume (ramp d ∘ f) + (4*d)*(∫ x, half f x) := by
  have hh : HasCompactSupport (half f) :=
    hf.2.1.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset (g:=fun t : ℝ => max t 0) (by simp) _)
  have hc : Continuous (half f) := hf.1.continuous.max continuous_const
  have hv := int_power (inside hd hf).1.continuous (inside hd hf).2.1
  have ht := (show Integrable (half f) volume from hc.integrable_of_hasCompactSupport hh).const_mul (4*d)
  unfold part mass
  rw [← integral_const_mul,← integral_add hv ht]
  exact integral_mono (int_power hc hh) (hv.add ht) (fun x => square hd (f x))

lemma half_price (h : Regular U) (hf : regular U f) :
    18.15 * part f ≤ area (node f) * budget f := by
  let c := ∫ x, half f x
  have hh (d : ℝ) (hd : 0 < d) :
      18.15 * part f ≤ area (node f) * budget f + 18.15 * (4*d)*c := by
    have hp := first_core (nodal_regular h hf) (inside hd hf)
    have hq := mul_le_mul_of_nonneg_left (kinetic_bound h hf hd)
      (show 0 ≤ area (node f) from ENNReal.toReal_nonneg)
    unfold c
    linarith only [hp,hq,error hf hd]
  have ht : Tendsto (fun d : ℝ => area (node f)*budget f + 18.15 * (4*d)*c)
      (𝓝[>] 0) (𝓝 (area (node f)*budget f)) := by
    have hc : Continuous (fun d : ℝ => area (node f)*budget f + 18.15 * (4*d)*c) :=
      by fun_prop
    simpa only [mul_zero,zero_mul,add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun d hd => hh d hd)


end FlatContainers.PlaneCore.Positive

