import Gpt.FlatDomainSobDomain

/-!
For any two graph vectors the weak directional derivatives are
skew with respect to the ambient L² pairing. This uses complex
conjugation as a real-linear operator and closure in both arguments.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {e : Fin d → E} {U : Set E}
    {p q : Pair 𝕜 μ d}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma conjugate_D {f : E → 𝕜} (hf : ContDiff ℝ ∞ f) (w x : E) :
    D w ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) ∘ f) x = conj (D w f x) := by
  have he := (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).hasFDerivAt.comp x
    ((hf.differentiable (by simp) x).hasFDerivAt)
  rw [D,he.fderiv]
  rfl

lemma skew_test (hp : p ∈ test 𝕜 μ e U) (hq : q ∈ test 𝕜 μ e U) (i : Fin d) :
    ⟪p.1,q.2 i⟫_𝕜 = -⟪p.2 i,q.1⟫_𝕜 := by
  obtain ⟨f,hf,_,_,hp,hp'⟩ := hp
  obtain ⟨g,hg,hc,_,hq,hq'⟩ := hq
  let h := (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) ∘ f
  have hh : ContDiff ℝ ∞ h := (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).contDiff.comp hf
  have h1 : ⟪p.1,q.2 i⟫_𝕜 = ∫ x, h x * D (e i) g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp,hq' i] with x hx hy
    rw [hx,hy,RCLike.inner_apply']
    rfl
  have h2 : ⟪p.2 i,q.1⟫_𝕜 = ∫ x, D (e i) h x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp' i,hq] with x hx hy
    rw [hx,hy,RCLike.inner_apply',← conjugate_D hf]
  rw [h1,h2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((continuous_D hh _).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hh.continuous.mul (continuous_D hg _)).integrable_of_hasCompactSupport
      (support_D hc _).mul_left)
    ((hh.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hh.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)

theorem skew_graph (hp : p ∈ graph 𝕜 μ e U) (hq : q ∈ graph 𝕜 μ e U) (i : Fin d) :
    ⟪p.1,q.2 i⟫_𝕜 = -⟪p.2 i,q.1⟫_𝕜 := by
  have hc : Continuous (fun t : Pair 𝕜 μ d => t.2 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  have hl : Continuous (fun t : Pair 𝕜 μ d => ⟪t.1,q.2 i⟫_𝕜) :=
    continuous_fst.inner continuous_const
  have hr : Continuous (fun t : Pair 𝕜 μ d => -⟪t.2 i,q.1⟫_𝕜) :=
    (hc.inner continuous_const).neg
  apply closure_minimal (s := (test 𝕜 μ e U : Set (Pair 𝕜 μ d))) _ (isClosed_eq hl hr) hp
  intro t ht
  have hl' : Continuous (fun z : Pair 𝕜 μ d => ⟪t.1,z.2 i⟫_𝕜) :=
    continuous_const.inner hc
  have hr' : Continuous (fun z : Pair 𝕜 μ d => -⟪t.2 i,z.1⟫_𝕜) :=
    (continuous_const.inner continuous_fst).neg
  exact closure_minimal (s := (test 𝕜 μ e U : Set (Pair 𝕜 μ d)))
    (fun _ hz => skew_test ht hz i) (isClosed_eq hl' hr') hq

theorem skew (u v : H10 𝕜 μ e U) (i : Fin d) :
    ⟪u.val,grad 𝕜 μ e U v i⟫_𝕜 = -⟪grad 𝕜 μ e U u i,v.val⟫_𝕜 :=
  skew_graph (grad_mem u) (grad_mem v) i

end FlatContainers.Sob
#print axioms FlatContainers.Sob.skew
