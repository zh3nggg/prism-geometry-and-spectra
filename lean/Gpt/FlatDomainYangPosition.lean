import Gpt.FlatDomainFKFirst
import Gpt.FlatDomainYangIBP
import Gpt.FlatDomainYangTower

/-!
Coordinate multiplication on any bounded open set. The global
multiplier is smoothly truncated outside a larger ball. The weak
product rule on the set itself retains the exact coordinate derivative.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Expansion
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace ComplexConjugate ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {n i j : ℕ}

open Metric

structure Position (U : Region) (k : Fin 2) where
  X : H →L[ℂ] H
  T : Domain U →ₗ[ℂ] Domain U
  self : ∀ u v, ⟪X u,v⟫_ℂ = ⟪u,X v⟫_ℂ
  lift : ∀ v, (T v).val = X v.val
  product : ∀ (v : Domain U) (l : Fin 2),
    G U (T v) l = X (G U v l) + if l = k then v.val else 0

def cart (k : Fin 2) : Point →L[ℝ] ℝ :=
  if k = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

lemma cart_axis (k l : Fin 2) : cart k (axes l) = if l = k then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [axes,cart]

lemma smooth_bound {f : Point → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from hc).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · rw [← Real.norm_eq_abs]
    exact (hB _ hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]
    exact le_max_right _ _

lemma smooth_scheme (U : Region) {f : Point → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    Nonempty (Scheme volume axes U U f (fun i => D (axes i) f)) := by
  obtain ⟨B,hB,h⟩ := smooth_bound hf.continuous hc
  obtain ⟨C,hC,h0⟩ := smooth_bound (continuous_D hf (axes 0)) (support_D hc _)
  obtain ⟨D,hD,h1⟩ := smooth_bound (continuous_D hf (axes 1)) (support_D hc _)
  refine ⟨fixed volume axes (show 0 ≤ B+C+D by positivity) hf inter_subset_left
    (fun x => by linarith [h x]) ?_⟩
  intro i x
  fin_cases i
  · exact (h0 x).trans (by linarith)
  · exact (h1 x).trans (by linarith)

lemma cart_exists (hU : Bornology.IsBounded U) (k : Fin 2) :
    ∃ f : Point → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ x ∈ U, ∀ l, D (axes l) f x = if l = k then 1 else 0 := by
  obtain ⟨r,hr,hb⟩ := hU.subset_ball_lt 0 (0:Point)
  let b : ContDiffBump (0:Point) := ⟨r,r+1,hr,by linarith⟩
  refine ⟨fun x => b x * cart k x,b.contDiff.mul (cart k).contDiff,b.hasCompactSupport.mul_right,?_⟩
  intro x hx l
  have he : (fun y => b y * cart k y) =ᶠ[𝓝 x] cart k := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball (hb hx)] with y hy
    change b y = 1 at hy
    rw [hy,one_mul]
  rw [D,he.fderiv_eq,(cart k).hasFDerivAt.fderiv,cart_axis]

theorem position (hU : Bornology.IsBounded U) (k : Fin 2) : Nonempty (Position U k) := by
  obtain ⟨f,hf,hc,he⟩ := cart_exists hU k
  obtain ⟨s⟩ := smooth_scheme U hf hc
  refine ⟨⟨s.bounded.mul ℂ,s.restrict ℂ,s.bounded.self,fun _ => rfl,?_⟩⟩
  intro v l
  rw [G,s.product]
  congr 1
  apply Lp.ext
  filter_upwards [(s.bounded_D l).act v.val,Sob.support v.property] with x hx hv
  rw [hx]
  by_cases hy : x ∈ U
  · rw [he x hy l]
    split <;> simp
  · split <;> simp [hv hy]

end FlatContainers.Plane.Dirichlet.Expansion
#print axioms FlatContainers.Plane.Dirichlet.Expansion.position
end


/-!
The coordinate commutator on a bounded open set is minus twice
the weak derivative. Its matrix elements include every eigenvalue
tie. The real part of its diagonal pairing with the coordinate
multiple is exactly the squared norm.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Expansion
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace ComplexConjugate ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {n i j : ℕ}

namespace Position
variable {k : Fin 2} (p : Position U k)

def source (k : Fin 2) (u : Domain U) := (-2:ℂ) • G U u k

lemma correction (u v : Domain U) :
    ⟪G U u,G U (p.T v)⟫_ℂ - ⟪G U (p.T u),G U v⟫_ℂ =
    ⟪u.val,source k v⟫_ℂ := by
  have hh : ⟪u.val,G U v k⟫_ℂ = -⟪G U u k,v.val⟫_ℂ := skew u v k
  rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_sub_distrib,
    Finset.sum_eq_single k]
  · rw [p.product,p.product,ite_eq_left rfl,ite_eq_left rfl,inner_add_right,inner_add_left,
      p.self,source,inner_smul_right,hh]
    ring
  · intro l _ hl
    rw [p.product,p.product,ite_eq_right hl,ite_eq_right hl,add_zero,add_zero,p.self,sub_self]
  · simp

lemma diagonal (u : Domain U) :
    (⟪source k u,p.X u.val⟫_ℂ).re = ‖u.val‖^2 := by
  have h : ⟪u.val,G U (p.T u) k⟫_ℂ = -⟪G U u k,(p.T u).val⟫_ℂ := skew u (p.T u) k
  rw [p.product,ite_eq_left rfl,inner_add_right,← p.self,p.lift,
    ← inner_conj_symm (p.X u.val) (G U u k)] at h
  have he := congrArg Complex.re h
  have hh : (⟪u.val,u.val⟫_ℂ).re = ‖u.val‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u.val
  simp only [Complex.add_re,Complex.neg_re,Complex.conj_re,hh] at he
  rw [source,inner_smul_left]
  norm_num [Complex.mul_re]
  linarith

variable (hu : Body U)

def entry (i j : ℕ) := ⟪wave hu j,p.X (wave hu i)⟫_ℂ

def square (i j : ℕ) := ‖p.entry hu i j‖^2

lemma symmetric (i j : ℕ) : p.square hu i j = p.square hu j i := by
  unfold square entry
  rw [← p.self,← inner_conj_symm (wave hu i) (p.X (wave hu j)),RCLike.norm_conj]

lemma exchange (i j : ℕ) :
    ⟪wave hu j,source k (vector hu i)⟫_ℂ =
      (↑(eigen U (j+1) - eigen U (i+1)) : ℂ) * p.entry hu i j := by
  have he := p.correction (vector hu j) (vector hu i)
  rw [modes hu j,← inner_conj_symm (G U (p.T (vector hu j))) (G U (vector hu i)),
    modes hu i,map_mul,Complex.conj_ofReal,inner_conj_symm,p.lift,p.lift,p.self] at he
  rw [Complex.ofReal_sub,sub_mul]
  exact he.symm

lemma source_norm (u : Domain U) (l : Fin 2) : ‖source l u‖^2 = 4*‖G U u l‖^2 := by
  rw [source,norm_smul,mul_pow]
  norm_num

end Position
end FlatContainers.Plane.Dirichlet.Expansion
#print axioms FlatContainers.Plane.Dirichlet.Expansion.Position.correction
#print axioms FlatContainers.Plane.Dirichlet.Expansion.Position.diagonal
#print axioms FlatContainers.Plane.Dirichlet.Expansion.Position.exchange
end
