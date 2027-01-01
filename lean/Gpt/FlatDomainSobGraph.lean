import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
The actual Euclidean test graph. All components live in a common
ambient L² space, so no change of ambient space is needed on restriction.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

abbrev Wave (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [MeasurableSpace E] (μ : Measure E) :=
  Lp 𝕜 2 μ

abbrev Grad (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [MeasurableSpace E] (μ : Measure E) (d : ℕ) :=
  PiLp 2 (fun _ : Fin d => Wave 𝕜 μ)

abbrev Pair (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [MeasurableSpace E] (μ : Measure E) (d : ℕ) :=
  Wave 𝕜 μ × Grad 𝕜 μ d

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {μ : Measure E} {e : Fin d → E} {U V : Set E}

def D (v : E) (f : E → 𝕜) (x : E) := fderiv ℝ f x v

omit [MeasurableSpace E] in
lemma continuous_D {f : E → 𝕜} (hf : ContDiff ℝ ∞ f) (v : E) : Continuous (D v f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

omit [MeasurableSpace E] in
lemma support_D {f : E → 𝕜} (hf : HasCompactSupport f) (v : E) : HasCompactSupport (D v f) :=
  hf.fderiv_apply ℝ v

def test (𝕜 : Type*) [RCLike 𝕜] (μ : Measure E) (e : Fin d → E) (U : Set E) :
    Submodule 𝕜 (Pair 𝕜 μ d) where
  carrier := {u | ∃ f : E → 𝕜, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
    u.1 =ᵐ[μ] f ∧ ∀ i, u.2 i =ᵐ[μ] D (e i) f}
  zero_mem' := by
    refine ⟨0,contDiff_const,HasCompactSupport.zero,by simp,Lp.coeFn_zero _ _ _,?_⟩
    intro i
    change ⇑(0 : Wave 𝕜 μ) =ᵐ[μ] D (e i) (0 : E → 𝕜)
    refine (Lp.coeFn_zero _ _ _).trans ?_
    filter_upwards with x
    rw [D,fderiv_zero]
    rfl
  add_mem' := by
    rintro u v ⟨f,hf,hcf,hsf,huf,hdf⟩ ⟨g,hg,hcg,hsg,hvg,hdg⟩
    refine ⟨f+g,hf.add hg,hcf.add hcg,(tsupport_add f g).trans (union_subset hsf hsg),
      (Lp.coeFn_add _ _).trans (huf.add hvg),?_⟩
    intro i
    change ⇑(u.2 i + v.2 i) =ᵐ[μ] _
    refine (Lp.coeFn_add _ _).trans (((hdf i).add (hdg i)).trans ?_)
    filter_upwards with x
    rw [Pi.add_apply,D,D,D,fderiv_add (hf.differentiable (by simp) x)
      (hg.differentiable (by simp) x)]
    rfl
  smul_mem' := by
    rintro c u ⟨f,hf,hcf,hsf,huf,hdf⟩
    have hs : tsupport (c • f) ⊆ tsupport f :=
      tsupport_smul_subset_right (fun _ => c) f
    refine ⟨c • f,contDiff_const.smul hf,
      hcf.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hsf,?_,?_⟩
    · change ⇑(c • u.1) =ᵐ[μ] _
      refine (Lp.coeFn_smul _ _).trans ?_
      filter_upwards [huf] with x hx
      simp only [Pi.smul_apply,hx]
    · intro i
      change ⇑(c • u.2 i) =ᵐ[μ] _
      refine (Lp.coeFn_smul _ _).trans ?_
      filter_upwards [hdf i] with x hx
      rw [Pi.smul_apply,hx,D,D,fderiv_const_smul (hf.differentiable (by simp) x)]
      rfl

def graph (𝕜 : Type*) [RCLike 𝕜] (μ : Measure E) (e : Fin d → E) (U : Set E) :=
  (test 𝕜 μ e U).topologicalClosure

lemma test_mono (h : U ⊆ V) : test 𝕜 μ e U ≤ test 𝕜 μ e V := by
  rintro u ⟨f,hf,hc,hs,hu,hd⟩
  exact ⟨f,hf,hc,hs.trans h,hu,hd⟩

lemma test_le : test 𝕜 μ e U ≤ graph 𝕜 μ e U := Submodule.le_topologicalClosure _

lemma graph_mono (h : U ⊆ V) : graph 𝕜 μ e U ≤ graph 𝕜 μ e V :=
  closure_mono (test_mono h)

end FlatContainers.Sob
