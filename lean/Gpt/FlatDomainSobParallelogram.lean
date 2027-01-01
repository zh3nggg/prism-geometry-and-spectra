import Gpt.FlatDomainSobRellich

/-!
For a minimizing sequence with Cauchy masses, the parallelogram law
forces the gradients to be Cauchy as well. Completeness of the domain
in the wave topology is not required.
-/
noncomputable section
namespace FlatContainers.Sob.Direct
open Filter
open scoped Topology InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    {A : X →ₗ[𝕜] Y} {W : Submodule 𝕜 X} {r : ℝ}

lemma gap (hr : ∀ v ∈ W, r*‖v‖^2 ≤ ‖A v‖^2)
    {u v : X} (hu : u ∈ W) (hv : v ∈ W) (h1 : ‖u‖ = 1) (h2 : ‖v‖ = 1) :
    dist (A u) (A v) ^ 2 ≤
      2 * ((‖A u‖^2 - r) + (‖A v‖^2 - r)) + r * dist u v ^ 2 := by
  have ha := hr (u+v) (W.add_mem hu hv)
  rw [map_add] at ha
  have hb := parallelogram_law_with_norm 𝕜 u v
  rw [h1,h2] at hb
  rw [dist_eq_norm,dist_eq_norm]
  linarith [congrArg (fun x => r*x) hb,parallelogram_law_with_norm 𝕜 (A u) (A v)]

theorem gradient_cauchy (hr : ∀ v ∈ W, r*‖v‖^2 ≤ ‖A v‖^2)
    (u : ℕ → X) (hu : ∀ m, u m ∈ W) (h1 : ∀ m, ‖u m‖ = 1)
    (h : CauchySeq u) (hl : Tendsto (fun m => ‖A (u m)‖^2) atTop (𝓝 r)) :
    CauchySeq (fun m => A (u m)) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at h ⊢
  have hfst : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hsnd : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hh := ((((hl.comp hfst).sub_const r).add ((hl.comp hsnd).sub_const r)).const_mul 2).add
    ((h.pow 2).const_mul r)
  rw [show 2*((r-r)+(r-r)) + r*(0:ℝ)^2 = 0 by ring] at hh
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun p => sq_nonneg _) (fun p => gap hr (hu p.1) (hu p.2) (h1 _) (h1 _)))
  simpa only [Function.comp_def,Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using hs

end FlatContainers.Sob.Direct
#print axioms FlatContainers.Sob.Direct.gradient_cauchy
