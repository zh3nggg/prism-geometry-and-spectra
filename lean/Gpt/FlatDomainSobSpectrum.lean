import Gpt.FlatDomainSobChart
import Gpt.FlatDomainSobInfinite
import Gpt.FlatDomainSobMove

/-!
Here the spectrum and its counting function are defined by the
graph-closure variational levels. The hypotheses do not posit any of
the count, translation, scale, direct-sum, compact-core, multiplier
or simultaneous prefix laws.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Sections Sections.Family Variational Sob
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {U : Region} {j : ℕ}

def spectrum (d : FiniteBelow) (s : Spans) (f : First) : Spectrum where
  value := eigen
  count := d.count
  counts := fun hu hj => d.counts hu hj
  empty := d.empty
  fk := fun {U} hu => (show (18:ℝ) ≤ 18.15 by norm_num).trans (f U hu)
  translate := fun {_} x {j} hu _ => translate hu x j
  scale := fun hu hs _ => scale hu hs _
  add := fun hu hv hd => d.add s hu hv hd
  sum := fun _ hu ho hd => d.sum s hu ho hd

theorem lists (d : FiniteBelow) (s : Spans) (f : First) : Lists (spectrum d s f) :=
  fun {U j} hu hj => s U hu j hj

theorem variational_window (d : FiniteBelow) (s : Spans) (f : First) (c : Charts)
    (hu : Body U) (hj : 1 ≤ j) {E : ℝ} (he : area U * eigen U j ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  chart_window f (fun _ _ => rfl) (lists d s f) c hu hj he

theorem variational_all (d : FiniteBelow) (s : Spans) (f : First) (c : Charts)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (eigen U)))
    (sine : (spectrum d s f).Sine H K) (hu : Body U) (hj : 1 ≤ j) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*j/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  square_all f (fun _ _ => rfl) (lists d s f) c.folds hc sine hu hj

theorem variational_size (d : FiniteBelow) (s : Spans) (f : First) (c : Charts)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (eigen U)))
    (sine : (spectrum d s f).Sine H K) (iso : (spectrum d s f).Isotropic)
    (hu : Body U) (hj : 1 ≤ j)
    (h : ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ j → eigen V i < eigen U i) :
    Spectrum.Size U j (75*(j:ℝ)) :=
  diameters f (fun _ _ => rfl) (lists d s f) c.folds hc sine iso hu hj h

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.spectrum
#print axioms FlatContainers.Plane.Dirichlet.variational_window
#print axioms FlatContainers.Plane.Dirichlet.variational_all
#print axioms FlatContainers.Plane.Dirichlet.variational_size
