import Gpt.FlatDomainSobBridge

/-!
The square and diameter conclusions with all variational levels
defined by the Euclidean Dirichlet graph. The remaining analytic
inputs are explicit. There is no assumption of a simultaneous cut
or of any Rayleigh estimate for a modified domain.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Sections Sections.Family Variational Sob
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {U : Region} {P t : ℝ} {a : Bool} {n : ℕ} {S : Spectrum}

def Folds := ∀ U, UnitArea U → ∀ a : Bool, ∀ P : ℝ, 0 < P →
  Gap U a P ∨ ∃ F : Fold U a P, Nonempty (Geometry F)

theorem inputs (hf : First) (hs : Represents S) (hl : Lists S) (hg : Folds) :
    S.Inputs H K := by
  intro U n E hu hn he a P hp
  rcases hg U hu a P hp with h|⟨F,⟨g⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨F,realizes hu.toBody hf hs hl g n E⟩

theorem square_window (hf : First) (hs : Represents S) (hl : Lists S) (hg : Folds)
    (hu : Body U) (hn : 1 ≤ n) {E : ℝ} (he : area U * eigen U n ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/8)) ∧
      ∀ j, 1 ≤ j → j ≤ n → eigen Y j ≤ eigen U j := by
  rw [← hs hu hn] at he
  obtain ⟨Y,hy,ha,hf,hle⟩ := Spectrum.physical_window (inputs hf hs hl hg) hu hn he
  refine ⟨Y,hy,ha,hf,?_⟩
  intro j hj hjn
  rw [← hs hy hj,← hs hu hj]
  exact hle j hj hjn

theorem square_all (hf : First) (hs : Represents S) (hl : Lists S) (hg : Folds)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (S.value U)))
    (sine : S.Sine H K) (hu : Body U) (hn : 1 ≤ n) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*n/8)) ∧
      ∀ j, 1 ≤ j → j ≤ n → eigen Y j ≤ eigen U j :=
  replace hs hc (inputs hf hs hl hg) sine hu hn

theorem diameters (hf : First) (hs : Represents S) (hl : Lists S) (hg : Folds)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (S.value U)))
    (sine : S.Sine H K) (iso : S.Isotropic) (hu : Body U) (hn : 1 ≤ n)
    (h : ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ n → eigen V i < eigen U i) :
    Spectrum.Size U n (75*(n:ℝ)) :=
  size hs hc (inputs hf hs hl hg) sine iso hu hn h

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.square_window
#print axioms FlatContainers.Plane.Dirichlet.square_all
#print axioms FlatContainers.Plane.Dirichlet.diameters
