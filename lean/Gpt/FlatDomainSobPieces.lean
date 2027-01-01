import Gpt.FlatDomainSobFirst
import Gpt.FlatDomainSobTrace
import Gpt.FlatDomainSobLocal

/-!
For every vector apply the one-dimensional Rayleigh test to the
localized products. The only spectral input is the scalar first-level
inequality for nonempty open sets.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open MeasureTheory Set Filter Sections Sections.Family Variational Sob
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {P : ℝ} {a : Bool} {F : Fold U a P} {N : ℕ}
    {p : Partition F.f.B N} {ψ : Fin 2 → Point → ℝ}

abbrev Along (F : Fold U a P) (u : Domain U) :=
  Trace F.f F.chart u.val (G U u)

def Split (F : Fold U a P) (p : Partition F.f.B N) (ψ : Fin 2 → Point → ℝ) :=
  ∀ i < N, ∃ V : Region, IsOpen V ∧ V ⊆ U ∩ F.chart ⁻¹' p.arc i ∧
    Nonempty (Scheme volume axes U V
      ((F.chart ⁻¹' p.arc i).indicator (eta p ∘ F.chart))
      (fun j => (F.chart ⁻¹' p.arc i).indicator (ψ j)))

theorem pieces (hu : Body U) (hf : First)
    (s : Scheme volume axes U U (eta p ∘ F.chart) ψ) (hs : Split F p ψ)
    (u : Domain U) (t : Along F u) (v : Along F (s.restrict ℂ u)) :
    F.f.Pieces p (damp p t.n) v.q := by
  intro i hi
  obtain ⟨V,hv,hv',⟨w⟩⟩ := hs i hi
  have hm : MeasurableSet (p.arc i) := measurableSet_Ioc
  have ha := hm.preimage t.slice.chart
  have hr := hu.toRegular.subset (hv'.trans inter_subset_left) hv
  have hl : area V ≤ F.f.occupied.real (p.arc i) := by
    rw [← F.occupied _ hm]
    exact measureReal_mono hv' (measure_ne_top_of_subset inter_subset_left hu.finite)
  have he : (∫ y in p.arc i, v.q y ∂F.f.base) = ‖G V (w.restrict ℂ u)‖^2 :=
    (v.localEnergy _ hm).trans (s.localEnergy ha w u).symm
  have hd : (∫ y in p.arc i, damp p t.n y ∂F.f.base) = ‖(w.restrict ℂ u).val‖^2 :=
    (t.slice.dampMass s.bounded hm).trans (s.localNorm ha w u).symm
  rw [hd,he]
  exact (fk hf hr _).trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.pieces
