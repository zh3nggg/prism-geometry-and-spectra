import Gpt.FlatDomainCylRoll

/-!
One period and its translate, including a free unitary phase.
Every intermediate half-open strip has the same mass.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

theorem selector (a b : ℝ) : Bound volume 1 ((band a b).indicator (fun _ => (1:ℝ))) := by
  refine ⟨(measurable_const.indicator (band_meas _ _)).aestronglyMeasurable,?_⟩
  filter_upwards with x
  by_cases hx : x ∈ band a b <;> simp [hx]

def clip (a b : ℝ) : H →L[ℂ] H := (selector a b).mul ℂ

lemma clip_ae (a b : ℝ) (u : H) :
    ⇑(clip a b u) =ᵐ[volume] (band a b).indicator (⇑u) := by
  refine ((selector a b).act u).trans ?_
  filter_upwards with x
  by_cases hx : x ∈ band a b <;> simp [hx]

lemma clip_eq {a b : ℝ} {u : H} :
    clip a b u = u ↔ ∀ᵐ x ∂volume, x ∉ band a b → u x = 0 := by
  constructor
  · intro h
    have hh := clip_ae a b u
    rw [h] at hh
    filter_upwards [hh] with x hx ho
    exact hx.trans (indicator_of_notMem ho _)
  · intro h
    apply Lp.ext
    filter_upwards [clip_ae a b u,h] with x hx ho
    by_cases hi : x ∈ band a b
    · exact hx.trans (indicator_of_mem hi _)
    · exact hx.trans ((indicator_of_notMem hi _).trans (ho hi).symm)

lemma clip_sq (a b : ℝ) (u : H) :
    ‖clip a b u‖^2 = ∫ x in band a b, ‖u x‖^2 := by
  rw [wave_norm,← integral_indicator (band_meas _ _)]
  apply integral_congr_ae
  filter_upwards [clip_ae a b u] with x hx
  by_cases hi : x ∈ band a b <;> simp [hx,hi]

lemma clip_split (u : H) {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) :
    ‖clip a d u‖^2 = ‖clip a b u‖^2 + ‖clip b d u‖^2 := by
  have hi : Integrable (fun x => ‖u x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [clip_sq,clip_sq,clip_sq,band_add hab hbd,
    setIntegral_union (band_disjoint _ _ _) (band_meas _ _) hi.integrableOn hi.integrableOn]

namespace Deck

variable (c : Deck) {b : ℝ} {u : H}

def translate : H →L[ℂ] H := LinearMap.mkContinuous
    (move ℂ volume c.step zero_lt_one) 1 fun u => by
  rw [one_mul]
  exact le_of_sq_le_sq (by simp [move_norm]) (norm_nonneg _)

lemma translate_ae (u : H) :
    ⇑(c.translate u) =ᵐ[volume] fun x => u (x-c.step) := by
  change ⇑(move ℂ volume c.step zero_lt_one u) =ᵐ[volume] _
  simpa only [back,inv_one,one_smul,Function.comp_def,sub_eq_add_neg] using
    move_ae c.step zero_lt_one u

def tile : H →L[ℂ] H := ContinuousLinearMap.id ℂ H + c.γ • c.translate

lemma tile_ae (u : H) :
    ⇑(c.tile u) =ᵐ[volume] fun x => u x + c.γ * u (x-c.step) := by
  refine (Lp.coeFn_add u (c.γ • c.translate u)).trans ?_
  filter_upwards [Lp.coeFn_smul c.γ (c.translate u),c.translate_ae u] with x hx ht
  simp only [Pi.add_apply,Pi.smul_apply,hx,ht,smul_eq_mul]

def chart (b : ℝ) := (clip b (b+c.P)).comp c.tile

lemma chart_base (hu : clip 0 c.P u = u) : c.chart 0 u = u := by
  rw [chart,ContinuousLinearMap.comp_apply,zero_add]
  have h := clip_eq.mp hu
  have h' : ∀ᵐ x ∂volume, x-c.step ∉ band 0 c.P → u (x-c.step) = 0 := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-c.step)).quasiMeasurePreserving.ae h
  apply Lp.ext
  filter_upwards [clip_ae 0 c.P (c.tile u),c.tile_ae u,h,h'] with x hx ht ho ho'
  by_cases hi : x ∈ band 0 c.P
  · have hs : x-c.step ∉ band 0 c.P :=
      fun h₁ => (sub_nonpos_of_le hi.2).not_gt h₁.1
    rw [hx,indicator_of_mem hi,ht,ho' hs,mul_zero,add_zero]
  · rw [hx,indicator_of_notMem hi,ho hi]

lemma chart_new (hu : clip 0 c.P u = u) (hb : b ∈ Icc 0 c.P) :
    ‖clip c.P (b+c.P) (c.tile u)‖^2 = ‖clip 0 b (c.tile u)‖^2 := by
  have h := clip_eq.mp hu
  have h' : ∀ᵐ x ∂volume, x+c.step ∉ band 0 c.P → u (x+c.step) = 0 :=
    (measurePreserving_add_right volume c.step).quasiMeasurePreserving.ae h
  have h'' : ∀ᵐ x ∂volume, x-c.step ∉ band 0 c.P → u (x-c.step) = 0 := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-c.step)).quasiMeasurePreserving.ae h
  rw [wave_norm,wave_norm,← integral_add_right_eq_self (μ := volume)
    (fun z => ‖clip c.P (b+c.P) (c.tile u) z‖^2) c.step]
  have τ := (measurePreserving_add_right volume c.step).quasiMeasurePreserving
  apply integral_congr_ae
  filter_upwards [τ.ae (clip_ae c.P (b+c.P) (c.tile u)),clip_ae 0 b (c.tile u),
    τ.ae (c.tile_ae u),c.tile_ae u,h',h''] with x hx hy ht hs ho ho'
  have he : x+c.step ∈ band c.P (b+c.P) ↔ x ∈ band 0 b := by simp [step,band]
  by_cases hi : x ∈ band 0 b
  · have hp : x+c.step ∉ band 0 c.P := fun hh =>
      (lt_add_of_pos_left c.P hi.1).not_ge hh.2
    have hn : x-c.step ∉ band 0 c.P := fun hh =>
      (sub_nonpos_of_le (hi.2.trans hb.2)).not_gt hh.1
    rw [hx,hy,indicator_of_mem (he.mpr hi),indicator_of_mem hi,ht,hs,
      ho hp,ho' hn,add_sub_cancel_right,zero_add,mul_zero,add_zero,norm_mul,c.unit,one_mul]
  · rw [hx,hy,indicator_of_notMem (mt he.mp hi),indicator_of_notMem hi]

lemma chart_sq (hu : clip 0 c.P u = u) (hb : b ∈ Icc 0 c.P) :
    ‖c.chart b u‖^2 = ‖u‖^2 := by
  have h := c.chart_base hu
  rw [chart,ContinuousLinearMap.comp_apply,zero_add] at h
  rw [chart,ContinuousLinearMap.comp_apply,clip_split _ hb.2 (le_add_of_nonneg_left hb.1),
    c.chart_new hu hb,add_comm,← clip_split _ hb.1 hb.2,h]

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.chart_sq
