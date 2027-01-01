import Gpt.FlatDomainLineWidth
import Gpt.FlatDomainFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
The reciprocal clock integrates the reciprocal of the total width.
It is strictly increasing, globally Lipschitz, and differentiates to
the prescribed speed almost everywhere. Its inverse, clamped outside
the target interval, is measurable without any upper bound on width.
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder
open MeasureTheory Set Filter Metric Sob Dirichlet
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {U : Region} {a : Bool} {P x y : ℝ} {w : Point → ℂ}

open Sections
namespace Width
variable {hp : 0 < P} (d : Width U a hp)

def speed (t : ℝ) := (d.g t)⁻¹
def clock (t : ℝ) := ∫ z in (0:ℝ)..t, d.speed z
def B := d.clock P
def K : ℝ≥0 := ⟨d.c⁻¹,(inv_pos.mpr d.pos).le⟩

lemma g_pos (x : ℝ) : 0 < d.g x := d.pos.trans_le (d.lower x)

lemma speed_pos (x : ℝ) : 0 < d.speed x := inv_pos.mpr (d.g_pos x)

lemma speed_le (x : ℝ) : d.speed x ≤ d.K := by
  change (d.g x)⁻¹ ≤ d.c⁻¹
  simpa only [one_div] using one_div_le_one_div_of_le d.pos (d.lower x)

lemma speed_meas : Measurable d.speed := d.measurable.inv

lemma speed_local : LocallyIntegrable d.speed volume := by
  apply locallyIntegrable_iff.mpr
  intro s hs
  have hi : IntegrableOn (fun _ => (d.K:ℝ)) s :=
    integrableOn_const hs.measure_lt_top.ne
  apply hi.mono' d.speed_meas.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (d.speed_pos x)]
  exact d.speed_le x

lemma speed_interval (x y : ℝ) : IntervalIntegrable d.speed volume x y :=
  intervalIntegrable_iff.mpr ((d.speed_local.integrableOn_isCompact isCompact_uIcc).mono_set
    uIoc_subset_uIcc)

lemma clock_deriv : ∀ᵐ x ∂volume, HasDerivAt d.clock (d.speed x) x :=
  (_root_.LocallyIntegrable.ae_hasDerivAt_integral d.speed_local).mono fun _ h => h 0

@[simp] lemma clock_zero : d.clock 0 = 0 := by simp [clock]

lemma clock_diff (x y : ℝ) : d.clock y - d.clock x = ∫ t in x..y, d.speed t :=
  intervalIntegral.integral_interval_sub_left (d.speed_interval 0 y) (d.speed_interval 0 x)

lemma strict : StrictMono d.clock := by
  intro x y h
  rw [← sub_pos,d.clock_diff]
  exact intervalIntegral.intervalIntegral_pos_of_pos (d.speed_interval x y) d.speed_pos h

lemma B_pos : 0 < d.B := d.clock_zero ▸ d.strict hp

lemma clock_control (h : x ≤ y) : d.clock y - d.clock x ≤ (d.K:ℝ)*(y-x) := by
  have hh := intervalIntegral.integral_mono_on h (d.speed_interval x y)
    (intervalIntegrable_const (c := (d.K:ℝ))) (fun z _ => d.speed_le z)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh
  rw [d.clock_diff]
  exact hh

lemma clock_lip : LipschitzWith d.K d.clock := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr (d.strict.monotone h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact d.clock_control h
  · rw [abs_of_nonneg (sub_nonneg.mpr (d.strict.monotone h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact d.clock_control h

lemma clock_mem (hx : x ∈ Ioc 0 P) : d.clock x ∈ Ioc 0 d.B :=
  ⟨d.clock_zero ▸ d.strict hx.1,d.strict.monotone hx.2⟩

lemma onto (hy : y ∈ Icc 0 d.B) : ∃ t ∈ Icc 0 P, d.clock t = y := by
  have he : y ∈ Icc (d.clock 0) (d.clock P) := by simpa [B] using hy
  exact intermediate_value_Icc hp.le d.clock_lip.continuous.continuousOn he

def back (s : ℝ) := Function.invFun d.clock (min d.B (max 0 s))

lemma clock_back (s : ℝ) : d.clock (d.back s) = min d.B (max 0 s) := by
  refine Function.invFun_eq ?_
  obtain ⟨t,_,ht⟩ := d.onto (y := min d.B (max 0 s))
    ⟨le_min d.B_pos.le (le_max_left _ _),min_le_left _ _⟩
  exact ⟨t,ht⟩

lemma back_mono : Monotone d.back := by
  intro x y h
  rw [← d.strict.le_iff_le,d.clock_back,d.clock_back]
  exact min_le_min le_rfl (max_le_max le_rfl h)

lemma back_clock (hx : x ∈ Ioc 0 P) : d.back (d.clock x) = x := by
  have h := d.clock_mem hx
  apply d.strict.injective
  rw [d.clock_back,max_eq_right h.1.le,min_eq_right h.2]

def u (s : ℝ) := d.g (d.back s)

lemma u_pos (s : ℝ) : 0 < d.u s := d.g_pos _

lemma u_meas : Measurable d.u := d.measurable.comp d.back_mono.measurable

lemma u_clock (hx : x ∈ Ioc 0 P) : d.u (d.clock x) = d.g x := by
  rw [u,d.back_clock hx]

end Width
end FlatContainers.Plane.Cylinder
#print axioms FlatContainers.Plane.Cylinder.Width.clock_deriv
#print axioms FlatContainers.Plane.Cylinder.Width.clock_lip
end


/-!
The reciprocal clock sends its speed times Lebesgue measure to ordinary
Lebesgue measure on its image. This follows by testing left half-lines.
Weighting this identity by u and u² recovers period and occupied area.
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder
open MeasureTheory Set Filter Metric Sob Dirichlet
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {U : Region} {a : Bool} {P x y : ℝ} {w : Point → ℂ}

open Sections
namespace Width
variable {hp : 0 < P} (d : Width U a hp)

lemma back_nonneg (s : ℝ) : 0 ≤ d.back s := by
  rw [← d.strict.le_iff_le,d.clock_zero,d.clock_back]
  exact le_min d.B_pos.le (le_max_left _ _)

lemma interval (s : ℝ) :
    (d.clock ⁻¹' Iic s) ∩ Ioc 0 P = Ioc 0 (d.back s) := by
  ext t
  change (d.clock t ≤ s ∧ 0 < t ∧ t ≤ P) ↔ 0 < t ∧ t ≤ d.back s
  rw [← d.strict.le_iff_le (a := t) (b := d.back s),d.clock_back]
  constructor
  · rintro ⟨hl,ht,hp⟩
    exact ⟨ht,le_min (d.strict.monotone hp) (hl.trans (le_max_right _ _))⟩
  · rintro ⟨ht,hl⟩
    have hh := (le_min_iff.mp hl)
    have h0 := d.strict ht
    rw [d.clock_zero] at h0
    exact ⟨(le_max_iff.mp hh.2).resolve_left h0.not_ge,ht,d.strict.le_iff_le.mp hh.1⟩

lemma cap_interval (s : ℝ) : Iic s ∩ Ioc 0 d.B = Ioc 0 (d.clock (d.back s)) := by
  rw [d.clock_back]
  ext t
  change (t ≤ s ∧ 0 < t ∧ t ≤ d.B) ↔ 0 < t ∧ t ≤ min d.B (max 0 s)
  constructor
  · rintro ⟨h,h0,h1⟩
    exact ⟨h0,le_min h1 (h.trans (le_max_right _ _))⟩
  · rintro ⟨h0,h⟩
    exact ⟨(le_max_iff.mp (le_min_iff.mp h).2).resolve_left h0.not_ge,h0,(le_min_iff.mp h).1⟩

theorem clock_map :
    (((volume.restrict (Ioc 0 P)).withDensity
      (fun t => ENNReal.ofReal (d.speed t))).map d.clock) = volume.restrict (Ioc 0 d.B) := by
  symm
  apply Measure.ext_of_Iic
  intro s
  have hm := d.clock_lip.continuous.measurable
  rw [Measure.restrict_apply measurableSet_Iic,Measure.map_apply hm measurableSet_Iic,
    withDensity_apply _ (measurableSet_Iic.preimage hm),
    Measure.restrict_restrict (measurableSet_Iic.preimage hm),
    d.interval,d.cap_interval,Real.volume_Ioc,sub_zero]
  have hi := (d.speed_interval 0 (d.back s)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => (d.speed_pos x).le),
    ← intervalIntegral.integral_of_le (d.back_nonneg s)]
  rfl

theorem weight {h : ℝ → ℝ} (hm : Measurable h) :
    (volume.restrict (Ioc 0 d.B)).withDensity (fun s => ENNReal.ofReal (h s)) =
      ((volume.restrict (Ioc 0 P)).withDensity
        (fun t => ENNReal.ofReal (d.speed t * h (d.clock t)))).map d.clock := by
  have hr := d.clock_lip.continuous.measurable
  have he : (fun t => ENNReal.ofReal (d.speed t * h (d.clock t))) =
      (fun t => ENNReal.ofReal (d.speed t)) * (fun t => ENNReal.ofReal (h (d.clock t))) := by
    funext t
    exact ENNReal.ofReal_mul (d.speed_pos t).le
  have hh : Measurable (fun t => ENNReal.ofReal (h (d.clock t))) :=
    (hm.comp hr).ennreal_ofReal
  rw [he,withDensity_mul _ d.speed_meas.ennreal_ofReal hh]
  ext A ha
  rw [← d.clock_map,withDensity_apply _ ha,setLIntegral_map ha hm.ennreal_ofReal hr,
    Measure.map_apply hr ha,withDensity_apply _ (ha.preimage hr)]

theorem square_map :
    (volume.restrict (Ioc 0 d.B)).withDensity (fun s => ENNReal.ofReal (d.u s^2)) =
      ((volume.restrict (Ioc 0 P)).withDensity
        (fun t => ENNReal.ofReal (d.g t))).map d.clock := by
  rw [d.weight (d.u_meas.pow_const 2)]
  apply congrArg (fun μ : Measure ℝ => μ.map d.clock)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [d.u_clock ht,speed,sq,← mul_assoc,inv_mul_cancel₀ (d.g_pos _).ne',one_mul]

theorem plain_map :
    (volume.restrict (Ioc 0 d.B)).withDensity (fun s => ENNReal.ofReal (d.u s)) =
      (volume.restrict (Ioc 0 P)).map d.clock := by
  rw [d.weight d.u_meas]
  apply congrArg (fun μ : Measure ℝ => μ.map d.clock)
  refine Eq.trans (withDensity_congr_ae (g := fun _ => 1) ?_) withDensity_one
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [d.u_clock ht,speed,inv_mul_cancel₀ (d.g_pos _).ne',ENNReal.ofReal_one]

def chart : Point → ℝ := d.clock ∘ (phase hp ∘ coord a)

lemma chart_meas : Measurable d.chart :=
  d.clock_lip.continuous.measurable.comp ((phase_meas hp).comp (coord_lip a).continuous.measurable)

lemma chart_map :
    (volume.restrict U).map d.chart =
    (volume.restrict (Ioc 0 d.B)).withDensity (fun s => ENNReal.ofReal (d.u s^2)) := by
  rw [d.square_map,← d.distribution,Measure.map_map d.clock_lip.continuous.measurable
    ((phase_meas hp).comp (coord_lip a).continuous.measurable)]
  rfl

end Width
end FlatContainers.Plane.Cylinder
#print axioms FlatContainers.Plane.Cylinder.Width.clock_map
#print axioms FlatContainers.Plane.Cylinder.Width.chart_map
end
