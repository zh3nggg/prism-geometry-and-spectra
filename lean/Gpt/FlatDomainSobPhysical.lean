import Gpt.FlatDomainSobReduction
import Gpt.ShapeGapRellich
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic.FinCases

/-!
Physical planar levels, with the discrete resolution and multiplicity
laws derived for all finite-area open sets, including unbounded sets.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n : ℕ} {a t : ℝ}

theorem compactness : Compactness := by
  intro U hu
  have he : axes = fun i => Module.Basis.finTwoProd ℝ i := by
    funext i
    fin_cases i <;> simp [axes]
  rw [he]
  exact Prism.ShapeGap.Compactness.rellich ℂ volume (Module.Basis.finTwoProd ℝ) hu.finite

theorem initial (hu : Body U) (n : ℕ) :
    ∃ b : Initial U (prefixV (eigen U) n), b.lower :=
  Initial.resolved (compactness U hu) hu n

def number (U : Region) (t : ℝ) := (finite_below compactness).count U t

theorem rank (hu : Body U) (hj : 1 ≤ j) : j ≤ number U t ↔ eigen U j ≤ t :=
  (finite_below compactness).counts hu hj

theorem union_count {ι : Type*} (L : ι → Region) (hu : Regular (⋃ i, L i))
    (ho : ∀ i, IsOpen (L i)) (hd : Pairwise (fun i j => Disjoint (L i) (L j))) (t : ℝ) :
    number (⋃ i, L i) t = ∑' i, number (L i) t :=
  (finite_below compactness).sum (spans compactness) hu ho hd t

theorem planar_window (f : First) (c : Charts)
    (hu : Body U) (hj : 1 ≤ j) {E : ℝ} (he : area U * eigen U j ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  compact_window compactness f c hu hj he

theorem planar_all (f : First) (c : Charts)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (eigen U)))
    (sine : (canonical compactness f).Sine H K) (hu : Body U) (hj : 1 ≤ j) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*j/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  compact_all compactness f c hc sine hu hj

theorem planar_size (f : First) (c : Charts)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (eigen U)))
    (sine : (canonical compactness f).Sine H K) (iso : (canonical compactness f).Isotropic)
    (hu : Body U) (hj : 1 ≤ j)
    (hm : ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ j → eigen V i < eigen U i) :
    Spectrum.Size U j (75*(j:ℝ)) :=
  compact_size compactness f c hc sine iso hu hj hm

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.compactness
#print axioms FlatContainers.Plane.Dirichlet.initial
#print axioms FlatContainers.Plane.Dirichlet.rank
#print axioms FlatContainers.Plane.Dirichlet.union_count
#print axioms FlatContainers.Plane.Dirichlet.planar_window
#print axioms FlatContainers.Plane.Dirichlet.planar_all
#print axioms FlatContainers.Plane.Dirichlet.planar_size
