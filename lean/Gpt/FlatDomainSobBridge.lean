import Gpt.FlatDomainSobPieces
import Gpt.FlatDomainSobInitial

/-!
Physical interface for a folded family. The data are independent of
the spectral list and of the choice of a first-level lower bound.
No finite-dimensional map into the cut domain is required as input.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open MeasureTheory Set Filter Sections Sections.Family Variational Sob
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {P t : ℝ} {a : Bool} {F : Fold U a P} {N j : ℕ}
    {p : Partition F.f.B N} {v : Fin j → ℝ} {S : Spectrum}

structure Weight (F : Fold U a P) (p : Partition F.f.B N) where
  ψ : Fin 2 → Point → ℝ
  scheme : Scheme volume axes U U (eta p ∘ F.chart) ψ
  slope : ∀ᵐ x ∂volume, ∑ i, ψ i x^2 = slopeEta F.f p (F.chart x)
  split : Split F p ψ

structure Truncation (F : Fold U a P) (p : Partition F.f.B N) (t : ℝ) where
  ψ : Fin 2 → Point → ℝ
  scheme : Scheme volume axes U (F.survivor p t) ((χ (levelZ t) ∘ axis p) ∘ F.chart) ψ
  slope : ∀ᵐ x ∂volume, ∑ i, ψ i x^2 = slopeChi F.f p (levelZ t) (F.chart x)

structure Geometry (F : Fold U a P) where
  trace : ∀ u : Domain U, Along F u
  weight : ∀ {N} (p : Partition F.f.B N), F.f.EqualMass p → Weight F p
  cut : ∀ {N} (p : Partition F.f.B N), F.f.EqualMass p → ∀ t, 0 < t → Truncation F p t

namespace Initial

variable (b : Initial U v) (hu : Body U) (hf : First) (g : Geometry F) (w : Weight F p)

def modes (b : Initial U v) (hu : Body U) (hf : First) (g : Geometry F) (w : Weight F p) :
    Modes F.f p v H K where
  basis := b.basis
  eta := b.weighted w.scheme
  grad := b.gradient w.scheme
  n := fun x => (g.trace (b.B x)).n
  q := fun x => (g.trace (b.B x)).q
  r := fun x => (g.trace (w.scheme.restrict ℂ (b.B x))).q
  original := fun x => (g.trace (b.B x)).test
  weighted := fun x => (g.trace (b.B x)).damped w.scheme.bounded
    (g.trace (w.scheme.restrict ℂ (b.B x)))
  fk := fun x => pieces hu hf w.scheme w.split (b.B x) (g.trace _) (g.trace _)
  mass := fun x => (g.trace (b.B x)).slice.total.trans (congrArg (fun r : ℝ => r^2) (b.ortho x))
  energy := fun x => (g.trace (b.B x)).energy.trans (b.energy x)
  eta_mass := fun x => (g.trace (b.B x)).slice.weighted w.scheme.bounded
  eta_energy := fun x => (g.trace (w.scheme.restrict ℂ (b.B x))).energy
  ims := fun x => (b.weighted_energy w.scheme x).trans
    (congrArg (fun z => _ + z) ((g.trace (b.B x)).slice.eta_cost w.slope))

def cut (b : Initial U v) (hu : Body U) (hf : First) (g : Geometry F) (w : Weight F p)
    (c : Truncation F p t) : Cut (b.modes hu hf g w) (form (F.survivor p t)) (levelZ t) where
  R := b.R c.scheme
  Z := b.Z c.scheme F.subset
  overlap := b.overlap c.scheme F.subset
  second := fun x => (g.trace (b.B x)).slice.second c.scheme.bounded
  fourth := fun x => (g.trace (b.B x)).slice.fourth c.scheme.bounded
  ims := fun x => (b.cut_energy c.scheme F.subset x).trans
    (congrArg (fun z => _ + z)
      ((g.trace (b.B x)).slice.chi_cost (g.trace (b.B x)).test c.slope))

end Initial

def Lists (S : Spectrum) := ∀ {U j}, Body U → 1 ≤ j →
  Nonempty (Initial U (prefixV (S.value U) j))

theorem realizes (hu : Body U) (hf : First) (hs : Represents S) (hl : Lists S)
    (g : Geometry F) (n : ℕ) (E : ℝ) : F.Realizes S n E H K := by
  intro p hp t ht hv
  refine ⟨form (F.survivor p t),fun i hi _ => (hs hv hi).symm,?_⟩
  intro j hj _
  obtain ⟨b⟩ := hl hu hj
  exact ⟨b.modes hu hf g (g.weight p hp),⟨b.cut hu hf g (g.weight p hp) (g.cut p hp t ht)⟩⟩

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.realizes
