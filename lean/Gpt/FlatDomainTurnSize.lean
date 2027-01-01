import Gpt.FlatDomainTurnPlane
import Gpt.FlatDomainUpper

/-!
Physical rotation invariance and the explicit planar bound for
diameters of the connected components of a minimizing open set.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Turn
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j : ℕ} {c s : ℝ}

lemma admissible (h : c^2+s^2 = 1) {a : ℝ} (ha : a ∈ (form U).admissible j) :
    a ∈ (form (rot c s '' U)).admissible j := by
  obtain ⟨hb,R,hi,he⟩ := ha
  have ht : Function.Injective (transport U h) := by
    intro u v huv
    exact Subtype.ext ((pull h).injective (congrArg Subtype.val huv))
  refine ⟨hb,(transport U h).comp R,ht.comp hi,?_⟩
  intro x
  let u : Domain U := R x
  change ‖G (rot c s '' U) (transport U h u)‖^2 ≤ a*‖transport U h u‖^2
  rw [derivative,norm]
  exact he x

lemma inequality (h : c^2+s^2 = 1) (hu : Body U) (j : ℕ) :
    eigen (rot c s '' U) j ≤ eigen U j := by
  apply le_csInf (show ((form U).admissible j).Nonempty from
    finite_trials volume axes hu.opens hu.inhabited j)
  exact fun _ ha => (form _).minmax (admissible h ha)

end FlatContainers.Plane.Dirichlet.Turn

namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob

variable {U : Region} {j : ℕ}

theorem isotropic : (canonical compactness first).Isotropic := by
  intro c s h U hu i _
  refine le_antisymm (Turn.inequality h hu.toBody i) ?_
  have hi := Turn.inequality (c := c) (s := -s) (by rwa [neg_sq]) (hu.rotate h).toBody i
  rw [Turn.invert h] at hi
  exact hi

theorem size_window (hu : Body U) (hj : 1 ≤ j)
    (hm : ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ j → eigen V i < eigen U i)
    {E : ℝ} (he : area U * eigen U j ≤ E) :
    Spectrum.Size U j E := by
  have h : (canonical compactness first).Minimal j U := hm
  have d : (canonical compactness first).Inputs H K :=
    inputs first (fun _ _ => rfl) (lists _ _ first) charts.folds
  exact h.size d isotropic hu hj he

theorem component_size (hu : Body U) (hj : 1 ≤ j)
    (hm : ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ j → eigen V i < eigen U i) :
    Spectrum.Size U j (75*(j:ℝ)) :=
  size_of_isotropic isotropic hu hj hm

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.isotropic
#print axioms FlatContainers.Plane.Dirichlet.size_window
#print axioms FlatContainers.Plane.Dirichlet.component_size
