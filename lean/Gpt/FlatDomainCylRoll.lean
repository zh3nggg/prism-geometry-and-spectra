import Gpt.FlatDomainSobMove
import Mathlib.MeasureTheory.Measure.Prod

/-!
Horizontal fundamental strips for a flat cylinder. We work on its
Euclidean cover and use one half-open period as the L² coordinate.
The open slit is used when a zero-trace domain is required.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def band (a b : ℝ) : Region := Prod.fst ⁻¹' Ioc a b

def strip (a b : ℝ) : Region := Prod.fst ⁻¹' Ioo a b

lemma band_meas (a b : ℝ) : MeasurableSet (band a b) := measurable_fst measurableSet_Ioc

lemma strip_open (a b : ℝ) : IsOpen (strip a b) := isOpen_Ioo.preimage continuous_fst

lemma away (a : ℝ) : ∀ᵐ z : Point ∂volume, z.1 ≠ a := by
  have ha : ∀ᵐ x : ℝ ∂volume, x ≠ a := by
    rw [ae_iff]
    simp
  exact Measure.quasiMeasurePreserving_fst.ae ha

lemma band_ae (a b : ℝ) : band a b =ᵐ[volume] strip a b := by
  filter_upwards [away b] with z hz
  exact ⟨fun h => ⟨h.1,lt_of_le_of_ne h.2 hz⟩,fun h => ⟨h.1,h.2.le⟩⟩

lemma band_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    band a c = band a b ∪ band b c := by
  unfold band
  rw [← preimage_union,Ioc_union_Ioc_eq_Ioc hab hbc]

lemma band_disjoint (a b c : ℝ) : Disjoint (band a b) (band b c) :=
  disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2

structure Deck where
  P : ℝ
  pos : 0 < P
  γ : ℂ
  unit : ‖γ‖ = 1

namespace Deck
variable (c : Deck) {b : ℝ} {U : Region}

abbrev step : Point := (c.P,0)

def Periodic (U : Region) : Prop := ∀ x : Point, x+c.step ∈ U ↔ x ∈ U

def slit (U : Region) (b : ℝ) := U ∩ strip b (b+c.P)

lemma slit_open (hu : IsOpen U) (b : ℝ) : IsOpen (c.slit U b) :=
  hu.inter (strip_open _ _)

lemma volume_band (hu : MeasurableSet U) (hp : c.Periodic U) (hb : b ∈ Icc 0 c.P) :
    volume (U ∩ band b (b+c.P)) = volume (U ∩ band 0 c.P) := by
  have h : (fun x : Point => x + c.step) ⁻¹' (U ∩ band c.P (b+c.P)) = U ∩ band 0 b := by
    ext x
    simp only [mem_preimage,mem_inter_iff,hp x,band,mem_Ioc,Prod.fst_add,step]
    simp
  have h' := (measurePreserving_add_right volume c.step).measure_preimage
    (hu.inter (band_meas c.P (b+c.P))).nullMeasurableSet
  rw [h] at h'
  rw [band_add hb.2 (le_add_of_nonneg_left hb.1),band_add hb.1 hb.2,
    inter_union_distrib_left,inter_union_distrib_left,
    measure_union ((band_disjoint _ _ _).mono inter_subset_right inter_subset_right)
      (hu.inter (band_meas _ _)),
    measure_union ((band_disjoint _ _ _).mono inter_subset_right inter_subset_right)
      (hu.inter (band_meas _ _)),h',add_comm]

lemma slit_ae (U : Region) (b : ℝ) :
    volume (c.slit U b) = volume (U ∩ band b (b+c.P)) := by
  apply measure_congr
  filter_upwards [band_ae b (b+c.P)] with x hx
  exact and_congr_right fun _ => hx.symm

lemma volume_slit (hu : MeasurableSet U) (hp : c.Periodic U) (hb : b ∈ Icc 0 c.P) :
    volume (c.slit U b) = volume (c.slit U 0) := by
  rw [c.slit_ae,c.slit_ae,zero_add,c.volume_band hu hp hb]

lemma area_slit (hu : MeasurableSet U) (hp : c.Periodic U) (hb : b ∈ Icc 0 c.P) :
    area (c.slit U b) = area (c.slit U 0) :=
  congrArg ENNReal.toReal (c.volume_slit hu hp hb)

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.volume_slit
