import Gpt.FlatDomainSobDual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
The space H¹₀(U) is the domain of the graph closure. The gradient map
is selected from the closed graph and its uniqueness gives linearity.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {μ : Measure E} {e : Fin d → E} {U V : Set E}

def dom (A : Submodule 𝕜 (Pair 𝕜 μ d)) : Submodule 𝕜 (Wave 𝕜 μ) :=
  A.map (LinearMap.fst 𝕜 _ _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma dom_iff {A : Submodule 𝕜 (Pair 𝕜 μ d)} {u : Wave 𝕜 μ} :
    u ∈ dom A ↔ ∃ g, (u,g) ∈ A := by
  constructor
  · rintro ⟨⟨v,g⟩,hp,he⟩
    change v = u at he
    exact ⟨g,he ▸ hp⟩
  · rintro ⟨g,hg⟩
    exact ⟨_,hg,rfl⟩

def H10 (𝕜 : Type*) [RCLike 𝕜] (μ : Measure E) (e : Fin d → E) (U : Set E) :=
  dom (graph 𝕜 μ e U)

lemma H10_mono (h : U ⊆ V) : H10 𝕜 μ e U ≤ H10 𝕜 μ e V :=
  Submodule.map_mono (graph_mono h)

lemma support {u : Wave 𝕜 μ} (h : u ∈ H10 𝕜 μ e U) : ∀ᵐ x ∂μ, x ∉ U → u x = 0 := by
  obtain ⟨g,hg⟩ := dom_iff.mp h
  obtain ⟨p,hp,hlim⟩ := mem_closure_iff_seq_limit.mp
    (show (u,g) ∈ closure (test 𝕜 μ e U : Set (Pair 𝕜 μ d)) from hg)
  have he (m : ℕ) : ∀ᵐ x ∂μ, x ∉ U → (p m).1 x = 0 := by
    obtain ⟨f,_,_,hs,hf,_⟩ := hp m
    filter_upwards [hf] with x hx h'
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport (fun ha => h' (hs ha))
  have hl : Tendsto (fun m => (p m).1) atTop (𝓝 u) := (continuous_fst.tendsto (u,g)).comp hlim
  obtain ⟨r,_,hr⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  filter_upwards [hr,ae_all_iff.mpr he] with x hx hz hu
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr
    (fun n => (hz (r n) hu).symm))

def pick (u : H10 𝕜 μ e U) : Grad 𝕜 μ d := (dom_iff.mp u.property).choose

lemma pick_mem (u : H10 𝕜 μ e U) : (u.val,pick u) ∈ graph 𝕜 μ e U :=
  (dom_iff.mp u.property).choose_spec

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

def grad (𝕜 : Type*) [RCLike 𝕜] (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E) (U : Set E) :
    H10 𝕜 μ e U →ₗ[𝕜] Grad 𝕜 μ d where
  toFun := pick
  map_add' u v := unique (pick_mem (u+v)) ((graph 𝕜 μ e U).add_mem (pick_mem u) (pick_mem v))
  map_smul' c u := unique (pick_mem (c • u)) ((graph 𝕜 μ e U).smul_mem c (pick_mem u))

lemma grad_mem (u : H10 𝕜 μ e U) :
    (u.val,grad 𝕜 μ e U u) ∈ graph 𝕜 μ e U := pick_mem u

lemma grad_eq {u : H10 𝕜 μ e U} {v : Grad 𝕜 μ d}
    (hv : (u.val,v) ∈ graph 𝕜 μ e U) : grad 𝕜 μ e U u = v := unique (grad_mem u) hv

lemma grad_restrict (h : U ⊆ V) (u : H10 𝕜 μ e U) :
    grad 𝕜 μ e V ⟨u.val,H10_mono h u.property⟩ = grad 𝕜 μ e U u :=
  grad_eq (graph_mono h (grad_mem u))

end FlatContainers.Sob
