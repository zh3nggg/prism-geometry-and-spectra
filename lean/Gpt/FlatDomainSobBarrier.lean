import Gpt.FlatDomainSobRellich
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
Compactness implies a finite number of linear constraints suffice to
force an arbitrarily high energy on the unit sphere. This argument is
independent of the existence of eigenvectors or of an eigenbasis.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {e : Fin d → E} {U : Set E}

namespace Direct

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] [AddCommGroup Z] [Module 𝕜 Z]

def readings (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 X] (s : Finset X) :
    X →ₗ[𝕜] (s → 𝕜) where
  toFun x i := ⟪i.val,x⟫_𝕜
  map_add' x y := by funext i; exact inner_add_right _ _ _
  map_smul' c x := by funext i; exact inner_smul_right _ _ _

lemma separated {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x,y⟫_𝕜 = 0) :
    1 ≤ dist x y := by
  have hh : dist x y ^ 2 = 2 := by
    rw [dist_eq_norm,norm_sub_sq (𝕜 := 𝕜),hx,hy,h]
    norm_num
  nlinarith [dist_nonneg (x := x) (y := y)]

lemma kernel_unit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Z]
    (R : Y →ₗ[𝕜] X) (hr : Function.Injective R)
    (P : X →ₗ[𝕜] Z) (hp : Module.finrank 𝕜 Z < Module.finrank 𝕜 Y) :
    ∃ y, P (R y) = 0 ∧ ‖R y‖ = 1 := by
  obtain ⟨y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := P.comp R) hp)
  have he : P (R y) = 0 := hy
  have hn' : R y ≠ 0 := fun h => hn (hr (h.trans (map_zero R).symm))
  refine ⟨((‖R y‖⁻¹ : ℝ) : 𝕜) • y,by rw [map_smul,map_smul,he,smul_zero],?_⟩
  rw [map_smul,norm_smul,RCLike.norm_ofReal,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn')]

lemma orthogonal_unit [FiniteDimensional 𝕜 Y]
    (R : Y →ₗ[𝕜] X) (hr : Function.Injective R)
    (V : Submodule 𝕜 X) [FiniteDimensional 𝕜 V]
    (hp : Module.finrank 𝕜 V < Module.finrank 𝕜 Y) :
    ∃ y, R y ∈ Vᗮ ∧ ‖R y‖ = 1 := by
  obtain ⟨y,hy,h1⟩ := kernel_unit R hr V.orthogonalProjectionOnto.toLinearMap hp
  exact ⟨y,Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hy,h1⟩

end Direct

theorem finite_barrier (hr : Rellich 𝕜 μ e U) (C : ℝ) :
    ∃ s : Finset (H10 𝕜 μ e U), ∀ u, Direct.readings 𝕜 s u = 0 → ‖u‖ = 1 →
      C ≤ ‖grad 𝕜 μ e U u‖^2 := by
  by_contra! h
  let P (u : H10 𝕜 μ e U) := ‖u‖ = 1 ∧ ‖grad 𝕜 μ e U u‖^2 < C
  have hg (s : Finset (H10 𝕜 μ e U)) : ∃ u, P u ∧ ∀ v ∈ s, ⟪v,u⟫_𝕜 = 0 := by
    obtain ⟨u,hu,h1,he⟩ := h s
    exact ⟨u,⟨h1,he⟩,fun v hv => congrFun hu ⟨v,hv⟩⟩
  obtain ⟨u,hu,hp⟩ := exists_seq_of_forall_finset_exists P (fun x y => ⟪x,y⟫_𝕜 = 0)
    (fun s _ => hg s)
  obtain ⟨φ,hφ,hc⟩ := hr u C (fun m => (hu m).1.le) (fun m => (hu m).2.le)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc 1 zero_lt_one
  exact (Direct.separated (hu _).1 (hu _).1 (hp _ _ (hφ (Nat.lt_succ_self N)))).not_gt
    (hN N le_rfl (N+1) (Nat.le_succ N))

end FlatContainers.Sob
#print axioms FlatContainers.Sob.finite_barrier
