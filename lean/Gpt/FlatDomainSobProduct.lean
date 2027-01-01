import Gpt.FlatDomainSobLimit

/-!
Product rule in the actual Dirichlet graph, with a possible change of
domain. The first limit uses graph density. The second uses uniform
bounds and almost-everywhere convergence on each L² component.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {μ : Measure E} {e : Fin d → E} {U V : Set E}
    {φ : E → ℝ} {ψ : Fin d → E → ℝ} {C : ℝ} {p : Pair 𝕜 μ d}

namespace Bound

def lift (h : Bound μ C φ) (k : ∀ i, Bound μ C (ψ i)) (p : Pair 𝕜 μ d) :
    Pair 𝕜 μ d :=
  (h.mul 𝕜 p.1,WithLp.toLp 2 (fun i => h.mul 𝕜 (p.2 i) + (k i).mul 𝕜 p.1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma continuous_lift (h : Bound μ C φ) (k : ∀ i, Bound μ C (ψ i)) :
    Continuous (h.lift (𝕜 := 𝕜) k) := by
  refine ((h.mul 𝕜).continuous.comp continuous_fst).prodMk ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  intro i
  exact ((h.mul 𝕜).continuous.comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)).add
    (((k i).mul 𝕜).continuous.comp continuous_fst)

lemma test_lift (h : Bound μ C φ) (k : ∀ i, Bound μ C (D (e i) φ))
    (hf : ContDiff ℝ ∞ φ) (hk : U ∩ tsupport φ ⊆ V) (hp : p ∈ test 𝕜 μ e U) :
    h.lift (ψ := fun i => D (e i) φ) k p ∈ test 𝕜 μ e V := by
  obtain ⟨f,hs,hc,hu,hv,hg⟩ := hp
  refine ⟨φ • f,hf.smul hs,hc.smul_left,
    (subset_inter ((tsupport_smul_subset_right φ f).trans hu)
      (tsupport_smul_subset_left φ f)).trans hk,?_,?_⟩
  · refine (h.act p.1).trans ?_
    filter_upwards [hv] with x hx
    rw [hx]
    rfl
  · intro i
    change ⇑(h.mul 𝕜 (p.2 i) + (k i).mul 𝕜 p.1) =ᵐ[μ] _
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [h.act (p.2 i),(k i).act p.1,hv,hg i] with x h₁ h₂ h₃ h₄
    rw [Pi.add_apply,h₁,h₂,h₃,h₄,D,D,D,
      fderiv_smul (hf.differentiable (by simp) x) (hs.differentiable (by simp) x)]
    rfl

lemma graph_lift (h : Bound μ C φ) (k : ∀ i, Bound μ C (D (e i) φ))
    (hf : ContDiff ℝ ∞ φ) (hk : U ∩ tsupport φ ⊆ V) (hp : p ∈ graph 𝕜 μ e U) :
    h.lift (ψ := fun i => D (e i) φ) k p ∈ graph 𝕜 μ e V := by
  have hc : IsClosed (graph 𝕜 μ e V : Set (Pair 𝕜 μ d)) :=
    (test 𝕜 μ e V).isClosed_topologicalClosure
  have hi : (test 𝕜 μ e U : Set (Pair 𝕜 μ d)) ⊆
      (h.lift (ψ := fun i => D (e i) φ) k) ⁻¹' (graph 𝕜 μ e V : Set (Pair 𝕜 μ d)) :=
    fun _ hx => test_le (h.test_lift k hf hk hx)
  exact closure_minimal hi
    (hc.preimage (h.continuous_lift (ψ := fun i => D (e i) φ) k)) hp

end Bound

namespace Scheme
variable [BorelSpace E] (s : Scheme μ e U V φ ψ)

theorem closed (hp : p ∈ graph 𝕜 μ e U) :
    s.bounded.lift s.bounded_D p ∈ graph 𝕜 μ e V := by
  let t (m : ℕ) := (s.uniform m).lift (ψ := fun i => D (e i) (s.F m)) (s.uniform_D m) p
  have hm (m : ℕ) : t m ∈ graph 𝕜 μ e V :=
    (s.uniform m).graph_lift (s.uniform_D m) (s.smooth m) (s.keep m) hp
  have ht : Tendsto t atTop (𝓝 (s.bounded.lift s.bounded_D p)) := by
    refine (Bound.limit s.uniform s.bounded s.value p.1).prodMk_nhds ?_
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr ?_)
    intro i
    exact (Bound.limit s.uniform s.bounded s.value (p.2 i)).add
      (Bound.limit (fun m => s.uniform_D m i) (s.bounded_D i) (s.derivative i) p.1)
  exact (test 𝕜 μ e V).isClosed_topologicalClosure.mem_of_tendsto ht (Eventually.of_forall hm)

theorem allowed {u : Wave 𝕜 μ} (h : u ∈ H10 𝕜 μ e U) :
    s.bounded.mul 𝕜 u ∈ H10 𝕜 μ e V := by
  obtain ⟨g,hg⟩ := dom_iff.mp h
  exact dom_iff.mpr ⟨_,s.closed hg⟩

def restrict (𝕜 : Type*) [RCLike 𝕜] : H10 𝕜 μ e U →ₗ[𝕜] H10 𝕜 μ e V :=
  ((s.bounded.mul 𝕜).toLinearMap.comp (H10 𝕜 μ e U).subtype).codRestrict _
    (fun u => s.allowed u.property)

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

theorem product (u : H10 𝕜 μ e U) (i : Fin d) :
    grad 𝕜 μ e V (s.restrict 𝕜 u) i =
      s.bounded.mul 𝕜 (grad 𝕜 μ e U u i) + (s.bounded_D i).mul 𝕜 u.val := by
  have he := grad_eq (u := s.restrict 𝕜 u) (s.closed (grad_mem u))
  exact congrArg (fun g : Grad 𝕜 μ d => g i) he

end Scheme
end FlatContainers.Sob
#print axioms FlatContainers.Sob.Scheme.allowed
#print axioms FlatContainers.Sob.Scheme.product
