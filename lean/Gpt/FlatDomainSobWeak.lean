import Gpt.FlatDomainSobRellich
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
The constrained Euler equation follows from variations along a single
line, with a second variation in the imaginary direction when working
over complex scalars.
-/
noncomputable section
namespace FlatContainers.Sob
open Filter
open scoped Topology InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    {A : X →ₗ[𝕜] Y} {W : Submodule 𝕜 X} {r : ℝ} {u : X}

namespace Direct
lemma linear_term {a b : ℝ} (hb : 0 ≤ b) (h : ∀ t : ℝ, 0 ≤ 2*t*a + t^2*b) : a = 0 := by
  by_contra hn
  specialize h (-a/(b+1))
  have hp : 0 < b+1 := by linarith
  field_simp at h
  nlinarith [sq_pos_of_ne_zero hn,mul_nonneg (sq_nonneg a) hb]

lemma expand (v w : X) (t : ℝ) :
    ‖v + (t : 𝕜) • w‖^2 =
      ‖v‖^2 + 2*t*RCLike.re ⟪v,w⟫_𝕜 + t^2*‖w‖^2 := by
  rw [norm_add_sq (𝕜 := 𝕜),inner_smul_right,RCLike.re_ofReal_mul,
    norm_smul,mul_pow,RCLike.norm_ofReal,sq_abs]
  ring

lemma real_weak (hr : ∀ v ∈ W, r*‖v‖^2 ≤ ‖A v‖^2) (hu : u ∈ W)
    (he : r*‖u‖^2 = ‖A u‖^2) (v : X) (hv : v ∈ W) :
    RCLike.re ⟪A u,A v⟫_𝕜 = r * RCLike.re ⟪u,v⟫_𝕜 := by
  apply sub_eq_zero.mp
  apply linear_term (sub_nonneg.mpr (hr v hv))
  intro t
  have hh := hr _ (W.add_mem hu (W.smul_mem (t : 𝕜) hv))
  rw [map_add,map_smul,expand (𝕜 := 𝕜),expand (𝕜 := 𝕜)] at hh
  linarith

end Direct

theorem weak_minimum (hr : ∀ v ∈ W, r*‖v‖^2 ≤ ‖A v‖^2) (hu : u ∈ W)
    (he : r*‖u‖^2 = ‖A u‖^2) (v : X) (hv : v ∈ W) :
    ⟪A u,A v⟫_𝕜 = (r : 𝕜) * ⟪u,v⟫_𝕜 := by
  apply RCLike.ext
  · rw [RCLike.re_ofReal_mul]
    exact Direct.real_weak hr hu he v hv
  · have hh := Direct.real_weak hr hu he _ (W.smul_mem (RCLike.I : 𝕜) hv)
    rw [map_smul,inner_smul_right,inner_smul_right,RCLike.I_mul_re,RCLike.I_mul_re] at hh
    rw [RCLike.im_ofReal_mul]
    linarith

/-- A constrained minimizer is an unconstrained eigenvector if the
excluded finite-dimensional subspace is weakly invariant. -/
theorem weak_complement {V : Submodule 𝕜 X} [FiniteDimensional 𝕜 V]
    (hr : ∀ v ∈ Vᗮ, r*‖v‖^2 ≤ ‖A v‖^2) (hu : u ∈ Vᗮ)
    (he : r*‖u‖^2 = ‖A u‖^2)
    (hi : ∀ w ∈ V, ∃ z ∈ V, ∀ v, ⟪A w,A v⟫_𝕜 = ⟪z,v⟫_𝕜)
    (v : X) : ⟪A u,A v⟫_𝕜 = (r : 𝕜) * ⟪u,v⟫_𝕜 := by
  obtain ⟨w,hw,y,hy,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := V) v
  obtain ⟨z,hz,hg⟩ := hi w hw
  have hw' := (V.mem_orthogonal' u).mp hu w hw
  have hz' : ⟪A u,A w⟫_𝕜 = 0 := inner_eq_zero_symm.mp
    ((hg u).trans ((V.mem_orthogonal u).mp hu z hz))
  rw [map_add,inner_add_right,inner_add_right,hw',hz',zero_add,zero_add]
  exact weak_minimum hr hu he y hy

end FlatContainers.Sob
#print axioms FlatContainers.Sob.weak_minimum
#print axioms FlatContainers.Sob.weak_complement
