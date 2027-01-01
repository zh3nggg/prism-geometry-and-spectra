import Gpt.FlatDomainLineEntry
import Gpt.FlatDomainYangSums
import Gpt.FlatDomainSineModel

/-!
Physical planar vector replacement with no spectral window.
The output is a single open set for the whole initial segment
of the Dirichlet spectrum, including multiplicities.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {U : Region} {j : ℕ}

theorem unrestricted (hu : Body U) (hj : 1 ≤ j) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*j/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  after_window Expansion.coordinates sine hu hj

theorem size_of_isotropic (iso : (canonical compactness first).Isotropic)
    (hu : Body U) (hj : 1 ≤ j)
    (hm : ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ j → eigen V i < eigen U i) :
    Spectrum.Size U j (75*(j:ℝ)) :=
  geometric_size charts Expansion.coordinates sine iso hu hj hm

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.unrestricted
#print axioms FlatContainers.Plane.Dirichlet.size_of_isotropic
