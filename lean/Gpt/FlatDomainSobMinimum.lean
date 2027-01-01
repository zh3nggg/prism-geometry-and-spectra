import Gpt.FlatDomainSobUnit
import Gpt.FlatDomainSobParallelogram
import Gpt.FlatDomainSobWeak

/-!
Existence of a normalized energy minimizer on any nonzero subspace
closed in the relative L² topology of the form domain.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {e : Fin d → E} {U : Set E}

theorem exists_minimum (hr : Rellich 𝕜 μ e U) (W : Submodule 𝕜 (H10 𝕜 μ e U))
    (hc : IsClosed (W : Set (H10 𝕜 μ e U))) (hn : ∃ u ∈ W, u ≠ 0) :
    ∃ u ∈ W, ‖u‖ = 1 ∧ ∀ v ∈ W, ‖grad 𝕜 μ e U u‖^2*‖v‖^2 ≤ ‖grad 𝕜 μ e U v‖^2 := by
  let A := grad 𝕜 μ e U
  let r := sInf (Direct.energies A W)
  obtain ⟨u,hu,h1,hb,hl⟩ := Direct.minimizing A W hn
  obtain ⟨φ,hφ,hs⟩ := hr u (r+1) (fun m => (h1 m).le) hb
  have hs' : CauchySeq (u ∘ φ) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hs ⊢
    exact hs
  have he : Tendsto (fun n => ‖A (u (φ n))‖^2) atTop (𝓝 r) := hl.comp hφ.tendsto_atTop
  have hg := Direct.gradient_cauchy (Direct.lower A W) (u ∘ φ)
    (fun m => hu _) (fun m => h1 _) hs' he
  obtain ⟨v,hv,hg'⟩ := graph_limit (u := u ∘ φ) hs hg
  refine ⟨v,hc.mem_of_tendsto hv (Eventually.of_forall fun m => hu _),?_,?_⟩
  · exact tendsto_nhds_unique hv.norm (tendsto_const_nhds.congr (fun m => (h1 _).symm))
  · have hh : ‖grad 𝕜 μ e U v‖^2 = r := tendsto_nhds_unique (hg'.norm.pow 2) he
    rw [hh]
    exact Direct.lower A W

theorem next_mode (hr : Rellich 𝕜 μ e U) (V : Submodule 𝕜 (H10 𝕜 μ e U))
    [FiniteDimensional 𝕜 V] (hn : ∃ u ∈ Vᗮ, u ≠ 0)
    (hi : ∀ w ∈ V, ∃ z ∈ V, ∀ v, ⟪grad 𝕜 μ e U w,grad 𝕜 μ e U v⟫_𝕜 = ⟪z,v⟫_𝕜) :
    ∃ u ∈ Vᗮ, ‖u‖ = 1 ∧
      (∀ v ∈ Vᗮ, ‖grad 𝕜 μ e U u‖^2*‖v‖^2 ≤ ‖grad 𝕜 μ e U v‖^2) ∧
      ∀ v, ⟪grad 𝕜 μ e U u,grad 𝕜 μ e U v⟫_𝕜 = ((‖grad 𝕜 μ e U u‖^2 : ℝ) : 𝕜) * ⟪u,v⟫_𝕜 := by
  obtain ⟨u,hu,h1,he⟩ := exists_minimum hr Vᗮ V.isClosed_orthogonal hn
  exact ⟨u,hu,h1,he,weak_complement he hu (by rw [h1]; ring) hi⟩

end FlatContainers.Sob
#print axioms FlatContainers.Sob.exists_minimum
#print axioms FlatContainers.Sob.next_mode
