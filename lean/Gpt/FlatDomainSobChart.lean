import Gpt.FlatDomainSobCompare
import Gpt.FlatDomainSobSlope
import Gpt.FlatDomainSobMask

/-!
For the variational plane theorem, retain a single reciprocal chart
and the disintegration of ordinary form vectors. All partitions, scalar
derivatives and smooth support-preserving multipliers follow from them.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open MeasureTheory Set Filter Sections Sections.Family Variational Sob
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {P t : ℝ} {a : Bool} {F : Fold U a P} {N j : ℕ}
    {p : Partition F.f.B N} {S : Spectrum}

structure Chart (F : Fold U a P) where
  reciprocal : Reciprocal volume axes F.f F.chart
  trace : ∀ u : Domain U, Along F u

namespace Chart
variable (c : Chart F)
include c

theorem split (hu : Body U) (p : Partition F.f.B N) :
    Split F p (fun j => D (axes j) (eta p ∘ F.chart)) := by
  intro i hi
  let A := F.chart ⁻¹' p.arc i
  let φ := eta p ∘ F.chart
  have hw : PositiveLip φ := c.reciprocal.toCircle.weight p
  have ht : PositiveLip (A.indicator φ) := c.reciprocal.toCircle.piece p hi
  let V := U ∩ {x | 0 < A.indicator φ x}
  have ho : IsOpen V := hu.opens.inter
    (isOpen_lt continuous_const ht.1.choose_spec.continuous)
  refine ⟨V,ho,?_,hw.restrict ht volume axes Subset.rfl⟩
  intro x hx
  refine ⟨hx.1,?_⟩
  by_contra hn
  have hh : 0 < A.indicator φ x := hx.2
  rw [indicator_of_notMem hn] at hh
  exact lt_irrefl _ hh

theorem weight (hu : Body U) (p : Partition F.f.B N) : Nonempty (Weight F p) := by
  obtain ⟨s⟩ := (c.reciprocal.toCircle.weight p).scalar volume axes
    (show U ∩ _ ⊆ U from inter_subset_left)
  exact ⟨⟨_,s,c.reciprocal.eta_slope p,c.split hu p⟩⟩

theorem cut (p : Partition F.f.B N) (ht : 0 < t) :
    Nonempty (Truncation F p t) := by
  have hv : U ∩ {x | 0 < ((χ (levelZ t) ∘ axis p) ∘ F.chart) x} ⊆ F.survivor p t :=
    fun x hx => ⟨hx.1,surviving p ht _ hx.2⟩
  obtain ⟨s⟩ := (c.reciprocal.toCircle.truncation p (levelZ_pos ht)).scalar volume axes hv
  exact ⟨⟨_,s,c.reciprocal.chi_slope p (levelZ_pos ht)⟩⟩

def geometry (c : Chart F) (hu : Body U) : Geometry F where
  trace := c.trace
  weight := fun p _ => Classical.choice (c.weight hu p)
  cut := fun p _ _ ht => Classical.choice (c.cut p ht)

end Chart

def Charts := ∀ U, UnitArea U → ∀ a : Bool, ∀ P : ℝ, 0 < P →
  Gap U a P ∨ ∃ F : Fold U a P, Nonempty (Chart F)

theorem Charts.folds (c : Charts) : Folds := by
  intro U hu a P hp
  rcases c U hu a P hp with h|⟨F,⟨g⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨F,⟨g.geometry hu.toBody⟩⟩

theorem chart_window (hf : First) (hs : Represents S) (hl : Lists S) (c : Charts)
    (hu : Body U) (hj : 1 ≤ j) {E : ℝ} (he : area U * eigen U j ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  square_window hf hs hl c.folds hu hj he

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.Chart.geometry
#print axioms FlatContainers.Plane.Dirichlet.chart_window
