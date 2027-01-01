import Gpt.FlatDomainSobSpectrum
import Gpt.FlatDomainSobDiscrete

/-!
Compactness is the only input needed for resolving the min-max levels
and all spectral counting laws. The low-energy replacement also uses the
first eigenvalue bound and the geometric chart with its slice inequality.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n : ℕ} {a t : ℝ}

def canonical (h : Compactness) (f : First) := spectrum (finite_below h) (spans h) f

theorem compact_window (h : Compactness) (f : First) (c : Charts)
    (hu : Body U) (hj : 1 ≤ j) {E : ℝ} (he : area U * eigen U j ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  variational_window (finite_below h) (spans h) f c hu hj he

theorem compact_all (h : Compactness) (f : First) (c : Charts)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (eigen U)))
    (sine : (canonical h f).Sine H K) (hu : Body U) (hj : 1 ≤ j) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*j/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  variational_all (finite_below h) (spans h) f c hc sine hu hj

theorem compact_size (h : Compactness) (f : First) (c : Charts)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (eigen U)))
    (sine : (canonical h f).Sine H K) (iso : (canonical h f).Isotropic)
    (hu : Body U) (hj : 1 ≤ j)
    (hm : ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ j → eigen V i < eigen U i) :
    Spectrum.Size U j (75*(j:ℝ)) :=
  variational_size (finite_below h) (spans h) f c hc sine iso hu hj hm

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.canonical
#print axioms FlatContainers.Plane.Dirichlet.compact_window
#print axioms FlatContainers.Plane.Dirichlet.compact_all
#print axioms FlatContainers.Plane.Dirichlet.compact_size
