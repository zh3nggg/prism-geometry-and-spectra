import Gpt.FlatDomainCylBundle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
Pass from a unitary deck generator to phase coordinates. No
diagonalizability hypothesis or simple spectrum is required.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Holonomy
open Module Module.End
open scoped InnerProductSpace ComplexConjugate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : F ≃ₗᵢ[ℂ] F) {d : ℕ}

abbrev op : Module.End ℂ F := A.toLinearEquiv.toLinearMap

lemma unit {μ : ℂ} (h : HasEigenvalue (op A) μ) : ‖μ‖ = 1 := by
  obtain ⟨v,hv,hv'⟩ := h.exists_hasEigenvector
  have he : A v = μ • v := mem_eigenspace_iff.mp hv
  have hh := congrArg norm he
  rw [A.norm_map,norm_smul] at hh
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv') (hh.symm.trans (one_mul _).symm)

lemma nonzero {μ : ℂ} (h : HasEigenvalue (op A) μ) : conj μ ≠ 0 := by
  intro hz
  have he : ‖conj μ‖ = 1 := by rw [Complex.norm_conj,unit A h]
  rw [hz,norm_zero] at he
  exact zero_ne_one he

lemma orthogonal :
    OrthogonalFamily ℂ (fun μ : Eigenvalues (op A) => eigenspace (op A) μ)
      (fun μ => (eigenspace (op A) μ).subtypeₗᵢ) := by
  rintro μ ν hne ⟨u,hu⟩ ⟨v,hv⟩
  have h₁ : A u = μ.val • u := mem_eigenspace_iff.mp hu
  have h₂ : A v = ν.val • v := mem_eigenspace_iff.mp hv
  have he := A.inner_map_map u v
  rw [h₁,h₂,inner_smul_left,inner_smul_right,← mul_assoc] at he
  change ⟪u,v⟫_ℂ = 0
  by_contra hn
  have hh : conj μ.val * ν.val = 1 :=
    mul_right_cancel₀ hn (he.trans (one_mul _).symm)
  have hμ : ‖μ.val‖ = 1 := unit A μ.property
  have hz : conj μ.val * μ.val = 1 := by rw [Complex.conj_mul',hμ]; simp
  exact hne (Subtype.ext (mul_left_cancel₀ (nonzero A μ.property) (hz.trans hh.symm)))

lemma invariant ⦃v : F⦄ (hv : v ∈ (⨆ μ, eigenspace (op A) μ)ᗮ) :
    op A v ∈ (⨆ μ, eigenspace (op A) μ)ᗮ := by
  have h (μ : ℂ) (u : F) (hu : u ∈ (eigenspace (op A) μ)ᗮ) :
      op A u ∈ (eigenspace (op A) μ)ᗮ := by
    intro w hw
    by_cases hz : w = 0
    · simp [hz]
    have hn := nonzero A (hasEigenvalue_of_hasEigenvector ⟨hw,hz⟩)
    have h₁ : A w = μ • w := mem_eigenspace_iff.mp hw
    have he := A.inner_map_map w u
    rw [h₁,inner_smul_left,hu w hw] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  rw [← Submodule.iInf_orthogonal] at hv ⊢
  exact (op A).iInf_invariant h v hv

variable [FiniteDimensional ℂ F]

lemma span : (⨆ μ, eigenspace (op A) μ)ᗮ = ⊥ := by
  let W := (⨆ μ, eigenspace (op A) μ)ᗮ
  by_contra hn
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue ((op A).restrict (invariant A))
  have h : eigenspace (op A) μ ⟂ W :=
    (Submodule.isOrtho_orthogonal_right _).mono_left (le_iSup _ _)
  exact (hasEigenvalue_iff.mp hμ) (eigenspace_restrict_eq_bot (invariant A) h.disjoint)

theorem split :
    DirectSum.IsInternal (fun μ : Eigenvalues (op A) => eigenspace (op A) μ) := by
  apply (orthogonal A).isInternal_iff.mpr
  change (⨆ μ : {μ // eigenspace (op A) μ ≠ ⊥}, eigenspace (op A) μ)ᗮ = ⊥
  rw [iSup_ne_bot_subtype,span]

structure Frame (d : ℕ) where
  basis : OrthonormalBasis (Fin d) ℂ F
  α : Fin d → Phase
  acts : ∀ i, A (basis i) = (α i).val • basis i

theorem frame (hd : Module.finrank ℂ F = d) : Nonempty (Frame A d) := by
  let I := (split A).subordinateOrthonormalBasisIndex hd
  refine ⟨⟨(split A).subordinateOrthonormalBasis hd (orthogonal A),
    fun i => ⟨(I i (orthogonal A)).val,unit A (I i (orthogonal A)).property⟩,?_⟩⟩
  intro i
  exact mem_eigenspace_iff.mp
    ((split A).subordinateOrthonormalBasis_subordinate hd i (orthogonal A))

variable {A} (B : Frame A d)

omit [FiniteDimensional ℂ F] in
theorem Frame.repr (v : F) (i : Fin d) :
    B.basis.repr (A v) i = (B.α i).val * B.basis.repr v i := by
  have he := A.inner_map_map (B.basis i) v
  rw [B.acts,inner_smul_left] at he
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,← he,← mul_assoc]
  have hz : (B.α i).val * conj (B.α i).val = 1 := by
    rw [mul_comm,Complex.conj_mul',(B.α i).property]
    simp
  rw [hz,one_mul]

end FlatContainers.Plane.Roll.Holonomy
#print axioms FlatContainers.Plane.Roll.Holonomy.frame
#print axioms FlatContainers.Plane.Roll.Holonomy.Frame.repr
end


/-!
The multiset of characters is intrinsic to the unitary operator.
For each phase, its coordinate fibre is a model of its eigenspace.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Holonomy.Frame
open Module Module.End
open scoped InnerProductSpace ComplexConjugate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {A : F ≃ₗᵢ[ℂ] F} {d : ℕ} (B C : Frame A d) (z : Phase)

abbrev Keys := {i : Fin d // B.α i = z}

def restrict : eigenspace (op A) z.val →ₗ[ℂ] (B.Keys z → ℂ) where
  toFun v i := B.basis.repr v.val i.val
  map_add' v w := by ext i; simp
  map_smul' t v := by ext i; simp

lemma vanishes (v : eigenspace (op A) z.val) (i : Fin d) (h : B.α i ≠ z) :
    B.basis.repr v.val i = 0 := by
  have he : A v.val = z.val • v.val := mem_eigenspace_iff.mp v.property
  have hh := B.repr v.val i
  rw [he,map_smul,PiLp.smul_apply,smul_eq_mul] at hh
  by_contra hn
  exact h (Subtype.ext (mul_right_cancel₀ hn hh.symm))

lemma injective : Function.Injective (B.restrict z) := by
  intro v w h
  apply Subtype.ext
  apply B.basis.repr.injective
  ext i : 1
  by_cases hi : B.α i = z
  · exact congrFun h ⟨i,hi⟩
  · rw [B.vanishes z v i hi,B.vanishes z w i hi]

lemma surjective : Function.Surjective (B.restrict z) := by
  classical
  intro y
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i =>
    if h : B.α i = z then y ⟨i,h⟩ else 0)
  let v := B.basis.repr.symm x
  have hx : B.basis.repr v = x := B.basis.repr.apply_symm_apply x
  have hv : v ∈ eigenspace (op A) z.val := by
    apply mem_eigenspace_iff.mpr
    change A v = z.val • v
    apply B.basis.repr.injective
    ext i : 1
    rw [B.repr,map_smul,PiLp.smul_apply,smul_eq_mul,hx]
    by_cases h : B.α i = z
    · rw [h]
    · have he : x i = 0 := dite_eq_right h
      rw [he,mul_zero,mul_zero]
  refine ⟨⟨v,hv⟩,?_⟩
  funext i
  change B.basis.repr v i.val = y i
  rw [hx]
  exact dite_eq_left i.property

open Classical in
theorem multiplicity : Fintype.card (B.Keys z) = Module.finrank ℂ (eigenspace (op A) z.val) := by
  let e := LinearEquiv.ofBijective (B.restrict z) ⟨B.injective z,B.surjective z⟩
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card]

theorem permutation : ∃ e : Fin d ≃ Fin d, ∀ i, C.α (e i) = B.α i := by
  classical
  let f (z : Phase) : B.Keys z ≃ C.Keys z :=
    Fintype.equivOfCardEq ((B.multiplicity z).trans (C.multiplicity z).symm)
  exact ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩

end FlatContainers.Plane.Roll.Holonomy.Frame
#print axioms FlatContainers.Plane.Roll.Holonomy.Frame.multiplicity
#print axioms FlatContainers.Plane.Roll.Holonomy.Frame.permutation
end


/-!
The form is invariant under reindexing coincident characters, so the
spectral prices do not depend on the chosen unitary eigenbasis.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

namespace Twist
variable {U : Region} {j d : ℕ} (T S : Twist d) (e : Fin d ≃ Fin d)
    (h : ∀ i, S.line i = T.line (e i))

def permute (U : Region) (h : ∀ i, S.line i = T.line (e i)) :
    T.domain U →ₗ[ℂ] S.domain U where
  toFun u := ⟨WithLp.toLp 2 (fun i => u.val (e i)),fun i => by
    change u.val (e i) ∈ (S.line i).space U
    rw [h i]
    exact u.property (e i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma permute_grad (h : ∀ i, S.line i = T.line (e i)) (u : T.domain U) (i : Fin d) :
    S.gradient U (T.permute S e U h u) i = T.gradient U u (e i) := by
  let v := S.extract i (T.permute S e U h u)
  have he : (v.val,T.gradient U u (e i)) ∈ (S.line i).closed U := by
    change (u.val (e i),T.gradient U u (e i)) ∈ (S.line i).closed U
    rw [h i]
    exact (T.line (e i)).grad_mem (T.extract (e i) u)
  exact (S.line i).grad_eq (v := v) he

lemma permute_energy (h : ∀ i, S.line i = T.line (e i)) (u : T.domain U) :
    ‖S.gradient U (T.permute S e U h u)‖^2 = ‖T.gradient U u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp_rw [T.permute_grad S e h]
  exact e.sum_comp (fun i => ‖T.gradient U u i‖^2)

lemma permute_mass (h : ∀ i, S.line i = T.line (e i)) (u : T.domain U) :
    ‖T.permute S e U h u‖^2 = ‖u‖^2 := by
  change ‖(T.permute S e U h u).val‖^2 = ‖u.val‖^2
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact e.sum_comp (fun i => ‖u.val i‖^2)

lemma permute_trial (h : ∀ i, S.line i = T.line (e i)) :
    (T.model U).admissible j ⊆ (S.model U).admissible j := by
  rintro a ⟨ha,R,hr,he⟩
  change Coeff j →ₗ[ℂ] T.domain U at R
  refine ⟨ha,(T.permute S e U h).comp R,?_,?_⟩
  · intro x y heq
    have hh := T.permute_mass S e h (R x - R y)
    change T.permute S e U h (R x) = T.permute S e U h (R y) at heq
    rw [map_sub,heq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
    exact hr (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh.symm)))
  · intro x
    change ‖S.gradient U (T.permute S e U h (R x))‖^2 ≤
      a*‖T.permute S e U h (R x)‖^2
    rw [T.permute_mass,T.permute_energy]
    exact he x

theorem level_eq (h : ∀ i, S.line i = T.line (e i)) (U : Region) (j : ℕ) :
    T.level U j = S.level U j := by
  have he : (T.model U).admissible j = (S.model U).admissible j :=
    Subset.antisymm (T.permute_trial S e h)
      (S.permute_trial T e.symm (fun i => by rw [h,e.apply_symm_apply]))
  exact congrArg sInf he

end Twist

namespace Holonomy
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {A : F ≃ₗᵢ[ℂ] F} {d : ℕ} (B C : Frame A d) (c : Deck)

theorem Frame.level_eq (U : Region) (j : ℕ) :
    (c.bundle B.α).level U j = (c.bundle C.α).level U j := by
  obtain ⟨e,he⟩ := C.permutation B
  exact Twist.level_eq _ _ e (fun i => by
    change c.phaseTwist (C.α i) = c.phaseTwist (B.α (e i))
    rw [he]) U j

end Holonomy
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Twist.level_eq
#print axioms FlatContainers.Plane.Roll.Holonomy.Frame.level_eq
end


/-!
Coordinate-free input for flat unitary bundles. The frame used for
the graph model is arbitrary and every price is frame independent.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Holonomy
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

universe u

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (c : Deck) (A : F ≃ₗᵢ[ℂ] F) {d j n : ℕ} {V E : ℝ} {U : Region}

def model (hd : Module.finrank ℂ F = d) : Twist d :=
  c.bundle (Classical.choice (frame A hd)).α

theorem level (hd : Module.finrank ℂ F = d) (B : Frame A d) (U : Region) (j : ℕ) :
    (model c A hd).level U j = (c.bundle B.α).level U j :=
  (Classical.choice (frame A hd)).level_eq B c U j

theorem window (ho : c.Opened U) (hE : 12 < E) (hp : 247*area (c.slit U 0)*E/396 ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (c.slit U 0)*E/396)) ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → area (c.slit U 0)*(model c R h).level U i ≤ E →
          Dirichlet.Vector.level r Y i ≤ (model c R h).level U i ∧
            (c.Across U → Dirichlet.Vector.level r Y i < (model c R h).level U i) := by
  obtain ⟨Y,hy,ha,hs,hle⟩ := c.bundle_window ho hE hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro X _ _ _ R r h hr
  exact hle r hr (Classical.choice (frame R h)).α

theorem all_orders (ho : c.Opened U) (hn : 1 ≤ n)
    (hp : 247*area (c.slit U 0)*TwoShapes.high n/396 ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (c.slit U 0)*TwoShapes.high n/396)) ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → i ≤ r*n →
          Dirichlet.Vector.level r Y i ≤ (model c R h).level U i ∧
            (c.Across U → Dirichlet.Vector.level r Y i < (model c R h).level U i) := by
  obtain ⟨Y,hy,ha,hs,hle⟩ := c.bundle_all ho hn hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro X _ _ _ R r h hr
  exact hle r hr (Classical.choice (frame R h)).α

theorem upper_window (hd : Module.finrank ℂ F = d) (hd' : 1 ≤ d) (hj : 1 ≤ j)
    (hE : 12 < E) (hp : 247*V*E/396 ≤ c.P^2) :
    (model c A hd).upper V j (Iic E) = Dirichlet.Vector.upperSet d univ V j (Iic E) ∧
    (model c A hd).upper V j (Iic E) = Dirichlet.Vector.upperSet d
      (square (Real.sqrt (247*V*E/396))) V j (Iic E) :=
  (model c A hd).upper_window hd' hj hE hp

theorem upper_all (hd : Module.finrank ℂ F = d) (hd' : 1 ≤ d) (hj : 1 ≤ j)
    (hp : 247*V*TwoShapes.high (index d j)/396 ≤ c.P^2) :
    (model c A hd).upper V j univ = Dirichlet.Vector.upperSet d univ V j univ ∧
    (model c A hd).upper V j univ = Dirichlet.Vector.upperSet d
      (square (Real.sqrt (247*V*TwoShapes.high (index d j)/396))) V j univ :=
  (model c A hd).upper_all hd' hj hp

end FlatContainers.Plane.Roll.Holonomy
#print axioms FlatContainers.Plane.Roll.Holonomy.level
#print axioms FlatContainers.Plane.Roll.Holonomy.window
#print axioms FlatContainers.Plane.Roll.Holonomy.all_orders
#print axioms FlatContainers.Plane.Roll.Holonomy.upper_window
#print axioms FlatContainers.Plane.Roll.Holonomy.upper_all
