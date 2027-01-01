import Gpt.FlatDomainSobBlock

/-!
Adjoin one normalized weak mode at the end of the actual ordered
coordinate list. All prior columns remain unchanged.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n : ℕ} {a t : ℝ}

namespace Initial
variable (b : Initial U (prefixV (eigen U) n)) (u : Domain U)

def head (n : ℕ) : Coeff (n+1) →ₗ[ℂ] Coeff n where
  toFun x := WithLp.toLp 2 (fun i => x i.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tail (n : ℕ) : Coeff (n+1) →ₗ[ℂ] ℂ where
  toFun x := x (Fin.last n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def adjoin : Coeff (n+1) →ₗ[ℂ] Domain U :=
  (b.B.comp (head n)) + (tail n).smulRight u

lemma head_diag (x : Coeff (n+1)) :
    head n (diag (prefixV (eigen U) (n+1)) x) =
    diag (prefixV (eigen U) n) (head n x) := rfl

lemma tail_diag (x : Coeff (n+1)) :
    tail n (diag (prefixV (eigen U) (n+1)) x) = (eigen U (n+1) : ℂ)*tail n x := rfl

lemma norm_split (x : Coeff (n+1)) :
    ‖x‖^2 = ‖head n x‖^2 + ‖tail n x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc,EuclideanSpace.norm_sq_eq]
  rfl

lemma nested : b.B.range ≤ (b.adjoin u).range := by
  rintro _ ⟨x,rfl⟩
  let y : Coeff (n+1) := WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (n+1) => ℂ) (fun i => x i) 0)
  have he : head n y = x := by
    ext i : 1
    change Fin.snoc (α := fun _ : Fin (n+1) => ℂ) (fun i => x i) (0 : ℂ) i.castSucc = x i
    rw [Fin.snoc_castSucc]
  have hz : tail n y = 0 := Fin.snoc_last (α := fun _ : Fin (n+1) => ℂ) (0:ℂ) (fun i => x i)
  refine ⟨y,?_⟩
  change b.B (head n y) + tail n y • u = _
  rw [he,hz,zero_smul,add_zero]

lemma adjoin_norm (hp : u ∈ b.B.rangeᗮ) (h1 : ‖u‖ = 1) (x : Coeff (n+1)) :
    ‖(b.adjoin u x).val‖ = ‖x‖ := by
  have hh : ⟪(b.B (head n x)).val,u.val⟫_ℂ = 0 :=
    (b.B.range.mem_orthogonal u).mp hp _ (LinearMap.mem_range_self b.B _)
  have hu : ‖u.val‖ = 1 := h1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(b.B (head n x)).val + tail n x • u.val‖ ^ 2 = _
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,hh,b.ortho,norm_smul,hu,norm_split x]
  simp

lemma adjoin_weak
    (hw : ∀ v, ⟪G U u,G U v⟫_ℂ = (eigen U (n+1) : ℂ) * ⟪u.val,v.val⟫_ℂ)
    (x : Coeff (n+1)) (v : Domain U) :
    ⟪G U (b.adjoin u x),G U v⟫_ℂ =
      ⟪(b.adjoin u (diag (prefixV (eigen U) (n+1)) x)).val,v.val⟫_ℂ := by
  change ⟪G U (b.B (head n x) + tail n x • u),G U v⟫_ℂ =
    ⟪(b.B (head n (diag (prefixV (eigen U) (n+1)) x))).val + tail n (diag (prefixV (eigen U) (n+1)) x) • u.val,v.val⟫_ℂ
  rw [map_add,map_smul,inner_add_left,inner_smul_left,hw,inner_add_left,inner_smul_left,
    head_diag,tail_diag,map_mul,Complex.conj_ofReal]
  have he := b.weak (head n x) v
  change ⟪G U (b.B (head n x)),G U v⟫_ℂ = _ at he
  rw [he]
  ring

def extend (hp : u ∈ b.B.rangeᗮ) (h1 : ‖u‖ = 1)
    (hw : ∀ v, ⟪G U u,G U v⟫_ℂ = (eigen U (n+1) : ℂ) * ⟪u.val,v.val⟫_ℂ) :
    Initial U (prefixV (eigen U) (n+1)) :=
  ⟨b.adjoin u,b.adjoin_norm u hp h1,b.adjoin_weak u hw⟩

end Initial
end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.Initial.extend
