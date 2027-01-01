import Gpt.FlatDomainSobRellich
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Direct minimization on a subspace. The infimum is taken over actual
unit vectors. The approximating sequence has a uniform energy bound.
-/
noncomputable section
namespace FlatContainers.Sob.Direct
open Filter Set
open scoped Topology InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : X →ₗ[𝕜] Y) (W : Submodule 𝕜 X)

def energies := {r : ℝ | ∃ u ∈ W, ‖u‖ = 1 ∧ ‖A u‖^2 = r}

lemma bounded : BddBelow (energies A W) := by
  refine ⟨0,?_⟩
  rintro r ⟨u,_,_,rfl⟩
  exact sq_nonneg _

lemma normalize {u : X} (hu : u ∈ W) (hn : u ≠ 0) :
    ‖A u‖^2 / ‖u‖^2 ∈ energies A W := by
  let c : 𝕜 := ↑(‖u‖⁻¹)
  have hc : ‖c‖ = ‖u‖⁻¹ := by
    rw [show c = (↑(‖u‖⁻¹) : 𝕜) from rfl,RCLike.norm_ofReal,abs_of_nonneg (by positivity)]
  refine ⟨c • u,W.smul_mem c hu,?_,?_⟩
  · rw [norm_smul,hc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [map_smul,norm_smul,hc,mul_pow,inv_pow,div_eq_mul_inv,mul_comm]

lemma lower (v : X) (hv : v ∈ W) : sInf (energies A W)*‖v‖^2 ≤ ‖A v‖^2 := by
  by_cases hn : v = 0
  · simp [hn]
  exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn))).mp
    (csInf_le (bounded A W) (normalize A W hv hn))

theorem minimizing (hn : ∃ u ∈ W, u ≠ 0) :
    ∃ u : ℕ → X, (∀ m, u m ∈ W) ∧ (∀ m, ‖u m‖ = 1) ∧
      (∀ m, ‖A (u m)‖^2 ≤ sInf (energies A W)+1) ∧
      Tendsto (fun m => ‖A (u m)‖^2) atTop (𝓝 (sInf (energies A W))) := by
  obtain ⟨x,hx,hx'⟩ := hn
  have he : (energies A W).Nonempty := ⟨_,normalize A W hx hx'⟩
  let r := sInf (energies A W)
  have hh (m : ℕ) : ∃ u ∈ W, ‖u‖ = 1 ∧ ‖A u‖^2 ≤ r+1/((m:ℝ)+1) := by
    obtain ⟨b,⟨u,hu,h1,rfl⟩,hb⟩ := exists_lt_of_csInf_lt he
      (show r < r+1/((m:ℝ)+1) from lt_add_of_pos_right _ (by positivity))
    exact ⟨u,hu,h1,hb.le⟩
  choose u hu h1 hr using hh
  refine ⟨u,hu,h1,fun m => (hr m).trans (add_le_add_right ?_ _),?_⟩
  · exact div_le_self zero_le_one (by simp)
  have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r
  rw [add_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun m => csInf_le (bounded A W) ⟨u m,hu m,h1 m,rfl⟩) hr

end FlatContainers.Sob.Direct
