import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Select a single subsequence on all smoothing scales. Boundedness
and equicontinuity give pointwise Cauchy averages. Convergence of
the integrals uses only finiteness of the ambient measure on the set.
-/

noncomputable section
namespace Prism.ShapeGap.Compactness
open Set Filter MeasureTheory Metric
open scoped Topology

variable {𝕜 : Type*} [RCLike 𝕜]

section
variable {X Y : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    [MetricSpace Y] [ProperSpace Y] [Zero Y] {F : ℕ → ℕ → X → Y}

lemma extract {B L : ℕ → ℝ} (hb : ∀ m j x, dist (F m j x) 0 ≤ B j)
    (hl : ∀ m j x y, dist (F m j x) (F m j y) ≤ L j*dist x y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j x, CauchySeq (fun m => F (φ m) j x) := by
  let c := TopologicalSpace.denseSeq X
  have hd : DenseRange c := TopologicalSpace.denseRange_denseSeq _
  let A (m : ℕ) (p : ℕ × ℕ) := F m p.1 (c p.2)
  have hc : IsCompact {f : ℕ × ℕ → Y | ∀ p, f p ∈ closedBall 0 (B p.1)} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have ha (m : ℕ) : A m ∈ {f : ℕ × ℕ → Y | ∀ p, f p ∈ closedBall 0 (B p.1)} :=
    fun p => mem_closedBall.mpr (hb _ _ _)
  obtain ⟨f,_,φ,hφ,hf⟩ := hc.tendsto_subseq ha
  refine ⟨φ,hφ,?_⟩
  intro j x
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hs : IsOpen {z | L j * dist x z < ε/3} :=
    isOpen_lt (continuous_const.mul (continuous_const.dist continuous_id)) continuous_const
  have hx : x ∈ {z | L j * dist x z < ε/3} := by
    change L j * dist x x < ε/3
    rw [dist_self,mul_zero]
    positivity
  obtain ⟨z,hz,i,rfl⟩ := mem_closure_iff.mp (hd x) _ hs hx
  change L j * dist x (c i) < ε/3 at hz
  have ht : CauchySeq (fun m => F (φ m) j (c i)) :=
    (tendsto_pi_nhds.mp hf (j,i)).cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht (ε/3) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn
  have h1 := (hl (φ m) j x (c i)).trans_lt hz
  have h2 := (hl (φ n) j x (c i)).trans_lt hz
  have h3 := hN m hm n hn
  apply lt_of_le_of_lt (dist_triangle _ (F (φ m) j (c i)) _)
  have h4 := dist_triangle (F (φ m) j (c i)) (F (φ n) j (c i)) (F (φ n) j x)
  rw [dist_comm (F (φ n) j (c i))] at h4
  linarith only [h1,h2,h3,h4]

end

lemma finite_window {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {B : ℝ} {F : ℕ → X → 𝕜} (hmeas : ∀ m, Measurable (F m))
    (hb : ∀ m x, ‖F m x‖ ≤ B) (hf : ∀ x, CauchySeq (fun m => F m x)) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, ‖F p.1 x - F p.2 x‖^2 ∂ν) atTop (𝓝 0) := by
  have hlim (x : X) : Tendsto (fun p : ℕ × ℕ => ‖F p.1 x - F p.2 x‖^2) atTop (𝓝 0) := by
    have hu := (cauchySeq_iff_tendsto_dist_atTop_0.mp (hf x)).pow 2
    simpa only [dist_eq_norm,zero_pow (by decide : (2:ℕ) ≠ 0)] using hu
  let G (p : ℕ × ℕ) (x : X) := ‖F p.1 x-F p.2 x‖^2
  have hg (p : ℕ × ℕ) : Measurable (G p) :=
    ((hmeas p.1).sub (hmeas p.2)).norm.pow_const _
  have he (p : ℕ × ℕ) (x : X) : ‖G p x‖ ≤ (B+B)^2 := by
    unfold G
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _))) _
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (l := (atTop : Filter (ℕ × ℕ))) (F := G) (f := fun _ => (0:ℝ)) (fun _ => (B+B)^2)
    (Eventually.of_forall fun p => (hg p).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall (he p))
    (integrable_const _) (Eventually.of_forall hlim)
  rw [integral_zero] at ht
  exact ht

#print axioms extract
#print axioms finite_window

end Prism.ShapeGap.Compactness

