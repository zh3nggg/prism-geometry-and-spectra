import Gpt.FlatDomainSobGraph

/-!
Test against smooth compactly supported scalar functions and integrate
by parts. The relation is closed in the ambient L² product. It follows
that a point of the closed graph has only one possible gradient.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {e : Fin d → E} {U : Set E}

def eval (g : E → ℝ) (u : Wave 𝕜 μ) := ∫ x, g x • u x ∂μ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma eval_cont {g : E → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Continuous (eval (𝕜 := 𝕜) (μ := μ) g) := by
  let v : E → 𝕜 := fun x => (g x : 𝕜)
  have hv : Continuous v := RCLike.continuous_ofReal.comp hg
  have hs : HasCompactSupport v := hc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset (g := fun r : ℝ => (r : 𝕜)) (by simp) g)
  have hm : MemLp v 2 μ := hv.memLp_of_hasCompactSupport hs
  have he : eval (𝕜 := 𝕜) (μ := μ) g = fun u => ⟪hm.toLp v,u⟫_𝕜 := by
    funext u
    rw [eval,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply',RCLike.real_smul_eq_coe_mul]
    simp [v]
  rw [he]
  exact continuous_const.inner continuous_id'

lemma test_ibp {p : Pair 𝕜 μ d} (hp : p ∈ test 𝕜 μ e U)
    (i : Fin d) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (_hc : HasCompactSupport g) :
    eval g (p.2 i) = -eval (D (e i) g) p.1 := by
  obtain ⟨f,hf,hcf,_,huf,hdf⟩ := hp
  have h₁ : eval g (p.2 i) = ∫ x, g x • D (e i) f x ∂μ :=
    integral_congr_ae ((hdf i).mono fun _ he => by simp only [he])
  have h₂ : eval (D (e i) g) p.1 = ∫ x, D (e i) g x • f x ∂μ :=
    integral_congr_ae (huf.mono fun _ he => by simp only [he])
  rw [h₁,h₂]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (((continuous_D hg _).smul hf.continuous).integrable_of_hasCompactSupport
      (hcf.smul_left))
    ((hg.continuous.smul (continuous_D hf _)).integrable_of_hasCompactSupport
      ((support_D hcf _).smul_left))
    ((hg.continuous.smul hf.continuous).integrable_of_hasCompactSupport hcf.smul_left)
    (fun x _ => hg.differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)

theorem graph_ibp {p : Pair 𝕜 μ d} (hp : p ∈ graph 𝕜 μ e U)
    (i : Fin d) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    eval g (p.2 i) = -eval (D (e i) g) p.1 := by
  have hl : Continuous (fun q : Pair 𝕜 μ d => eval g (q.2 i)) :=
    (eval_cont hg.continuous hc).comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  have hr : Continuous (fun q : Pair 𝕜 μ d => -eval (D (e i) g) q.1) :=
    ((eval_cont (continuous_D hg _) (support_D hc _)).comp continuous_fst).neg
  exact closure_minimal (s := (test 𝕜 μ e U : Set (Pair 𝕜 μ d)))
    (fun _ h => test_ibp h i hg hc) (isClosed_eq hl hr) hp

theorem unique {u : Wave 𝕜 μ} {g h : Grad 𝕜 μ d}
    (hg : (u,g) ∈ graph 𝕜 μ e U) (hh : (u,h) ∈ graph 𝕜 μ e U) :
    g = h := by
  ext i
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (g i)).locallyIntegrable (by norm_num))
    ((Lp.memLp (h i)).locallyIntegrable (by norm_num))
  intro f hf hc
  exact (graph_ibp hg i hf hc).trans (graph_ibp hh i hf hc).symm

end FlatContainers.Sob
