import Gpt.FlatDomainSobProduct

/-!
The indicator of a whole open summand restricts a Dirichlet vector to
that summand. This discontinuous multiplier need not be globally
Lipschitz. It is locally constant on the union of the two domains.
-/
noncomputable section
namespace FlatContainers.Sob.Summand
open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {e : Fin d → E} {A B : Set E} {p : Pair 𝕜 μ d}

def mask (A : Set E) := A.indicator (fun _ => (1:ℝ))

omit [NormedSpace ℝ E] in
lemma coefficient (ha : IsOpen A) : Bound μ 1 (mask A) := by
  refine ⟨(measurable_const.indicator ha.measurableSet).aestronglyMeasurable,?_⟩
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [mask,hx]

omit [NormedSpace ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
lemma zero_scalar : Bound μ 1 (fun _ => (0:ℝ)) :=
  ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => by simp⟩

omit [NormedSpace ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
lemma zero_apply (u : Wave 𝕜 μ) :
    (zero_scalar (μ := μ)).mul 𝕜 u = 0 := by
  apply Lp.ext
  filter_upwards [zero_scalar.act u,Lp.coeFn_zero 𝕜 2 μ] with x hx he
  rw [hx,he,zero_smul]
  rfl

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma germs (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    {f : E → 𝕜} (hs : tsupport f ⊆ A ∪ B) (x : E) :
    (x ∈ A ∧ A.indicator f =ᶠ[𝓝 x] f) ∨ (x ∉ A ∧ A.indicator f =ᶠ[𝓝 x] fun _ => 0) := by
  by_cases hx : x ∈ A
  · refine Or.inl ⟨hx,?_⟩
    filter_upwards [ha.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  refine Or.inr ⟨hx,?_⟩
  by_cases h : x ∈ B
  · filter_upwards [hb.mem_nhds h] with y hy
    exact indicator_of_notMem (fun hz => disjoint_left.mp hd hz hy) _
  have hn : x ∉ tsupport f := fun hh => (hs hh).elim hx h
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with y hy
  by_cases hz : y ∈ A
  · exact (indicator_of_mem hz _).trans (image_eq_zero_of_notMem_tsupport hy)
  · exact indicator_of_notMem hz _

lemma test_project (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    (hp : p ∈ test 𝕜 μ e (A ∪ B)) :
    (coefficient ha).lift (ψ := fun _ _ => 0) (fun _ => zero_scalar) p ∈ test 𝕜 μ e A := by
  obtain ⟨f,hf,hc,hs,hu,hg⟩ := hp
  have ht : tsupport (A.indicator f) ⊆ tsupport f :=
    closure_mono (fun x hx => by
      by_cases ha' : x ∈ A
      · exact fun hz => hx ((indicator_of_mem ha' _).trans hz)
      · exact False.elim (hx (indicator_of_notMem ha' _)))
  have ht' : tsupport (A.indicator f) ⊆ Bᶜ := by
    refine closure_minimal (fun x hx h => ?_) hb.isClosed_compl
    exact hx (indicator_of_notMem (fun hz => disjoint_left.mp hd hz h) _)
  have he : tsupport (A.indicator f) ⊆ A :=
    fun x hx => (hs (ht hx)).resolve_right (ht' hx)
  refine ⟨A.indicator f,?_,hc.of_isClosed_subset (isClosed_tsupport _) ht,he,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases germs ha hb hd hs x with ⟨_,h⟩|⟨_,h⟩
    · exact hf.contDiffAt.congr_of_eventuallyEq h
    · exact contDiffAt_const.congr_of_eventuallyEq h
  · refine ((coefficient ha).act p.1).trans ?_
    filter_upwards [hu] with x hx
    by_cases h : x ∈ A <;> simp [hx,mask,h]
  · intro i
    change ⇑((coefficient ha).mul 𝕜 (p.2 i) + zero_scalar.mul 𝕜 p.1) =ᵐ[μ] _
    rw [zero_apply,add_zero]
    refine ((coefficient ha).act (p.2 i)).trans ?_
    filter_upwards [hg i] with x hx
    rcases germs ha hb hd hs x with ⟨hh,h⟩|⟨hh,h⟩
    · simp [hx,mask,hh,D,h.fderiv_eq]
    · simp [mask,hh,D,h.fderiv_eq]

lemma graph_project (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    (hp : p ∈ graph 𝕜 μ e (A ∪ B)) :
    (coefficient ha).lift (ψ := fun _ _ => 0) (fun _ => zero_scalar) p ∈ graph 𝕜 μ e A := by
  have hc : IsClosed (graph 𝕜 μ e A : Set (Pair 𝕜 μ d)) :=
    (test 𝕜 μ e A).isClosed_topologicalClosure
  exact closure_minimal
    (t := (coefficient ha).lift (ψ := fun _ _ => 0) (fun _ => zero_scalar) ⁻¹'
      (graph 𝕜 μ e A : Set (Pair 𝕜 μ d)))
    (s := (test 𝕜 μ e (A ∪ B) : Set (Pair 𝕜 μ d)))
    (fun _ h => test_le (test_project ha hb hd h))
    (hc.preimage ((coefficient ha).continuous_lift (ψ := fun _ _ => 0) (fun _ => zero_scalar))) hp

lemma allowed (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    {u : Wave 𝕜 μ} (h : u ∈ H10 𝕜 μ e (A ∪ B)) :
    (coefficient ha).mul 𝕜 u ∈ H10 𝕜 μ e A := by
  obtain ⟨g,hg⟩ := dom_iff.mp h
  exact dom_iff.mpr ⟨_,graph_project ha hb hd hg⟩

end FlatContainers.Sob.Summand
