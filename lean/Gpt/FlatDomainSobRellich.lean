import Gpt.FlatDomainSobDomain

/-!
The compactness input concerns the wave alone. The closed graph permits
a passage to the domain for sequences Cauchy in both components.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {e : Fin d → E} {U : Set E}

def Rellich (𝕜 : Type*) [RCLike 𝕜] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : Fin d → E) (U : Set E) : Prop :=
  ∀ (u : ℕ → H10 𝕜 μ e U) (C : ℝ), (∀ m, ‖(u m).val‖ ≤ 1) →
    (∀ m, ‖grad 𝕜 μ e U (u m)‖^2 ≤ C) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun m => (u (φ m)).val)

theorem graph_limit {u : ℕ → H10 𝕜 μ e U} (h : CauchySeq (fun m => (u m).val))
    (hg : CauchySeq (fun m => grad 𝕜 μ e U (u m))) :
    ∃ v, Tendsto u atTop (𝓝 v) ∧
      Tendsto (fun m => grad 𝕜 μ e U (u m)) atTop (𝓝 (grad 𝕜 μ e U v)) := by
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨g,hl⟩ := cauchySeq_tendsto_of_complete hg
  have hc : IsClosed (graph 𝕜 μ e U : Set (Pair 𝕜 μ d)) :=
    (test 𝕜 μ e U).isClosed_topologicalClosure
  have hm : (v,g) ∈ graph 𝕜 μ e U := hc.mem_of_tendsto (hv.prodMk_nhds hl)
    (Eventually.of_forall fun m => grad_mem (u m))
  let w : H10 𝕜 μ e U := ⟨v,dom_iff.mpr ⟨g,hm⟩⟩
  refine ⟨w,tendsto_subtype_rng.mpr hv,?_⟩
  rw [grad_eq (u := w) hm]
  exact hl

end FlatContainers.Sob
#print axioms FlatContainers.Sob.graph_limit
