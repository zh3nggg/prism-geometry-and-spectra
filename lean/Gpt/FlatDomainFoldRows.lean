import Gpt.FlatDomainFoldDomain

/-!
Insert each scalar row using its own phase. A missing fibre makes
this isometry onto for every unitary. Consequently all its levels
with multiplicities are the scalar planar levels repeated by rank.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Envelope
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

namespace Twist

variable {b : ℝ} {U : Region} {j d : ℕ} (T : Twist d)

def assemble (ho : T.base.Opened U) (hb : b ∈ Icc 0 T.P) :
    Dirichlet.Vector.domain d (T.base.slit U b) →ₗ[ℂ] T.domain U where
  toFun v := ⟨WithLp.toLp 2 fun i =>
    ((T.line i).insert (T.opened ho i).per hb (Dirichlet.Vector.extract i v)).val,
    fun i => ((T.line i).insert (T.opened ho i).per hb (Dirichlet.Vector.extract i v)).property⟩
  map_add' v w := by
    apply Subtype.ext
    ext i : 1
    change ((T.line i).insert (T.opened ho i).per hb (Dirichlet.Vector.extract i (v+w))).val =
      ((T.line i).insert (T.opened ho i).per hb (Dirichlet.Vector.extract i v)).val +
      ((T.line i).insert (T.opened ho i).per hb (Dirichlet.Vector.extract i w)).val
    let A : Domain (T.base.slit U b) →ₗ[ℂ] (T.line i).space U :=
      (T.line i).insert (T.opened ho i).per hb
    exact congrArg Subtype.val (map_add (A.comp (Dirichlet.Vector.extract i)) v w)
  map_smul' t v := by
    apply Subtype.ext
    ext i : 1
    change ((T.line i).insert (T.opened ho i).per hb (Dirichlet.Vector.extract i (t • v))).val =
      t • ((T.line i).insert (T.opened ho i).per hb (Dirichlet.Vector.extract i v)).val
    let A : Domain (T.base.slit U b) →ₗ[ℂ] (T.line i).space U :=
      (T.line i).insert (T.opened ho i).per hb
    exact congrArg Subtype.val (map_smul (A.comp (Dirichlet.Vector.extract i)) t v)

lemma assemble_mass (ho : T.base.Opened U) (hb : b ∈ Icc 0 T.P)
    (v : Dirichlet.Vector.domain d (T.base.slit U b)) :
    ‖T.assemble ho hb v‖^2 = ‖v‖^2 := by
  rw [T.mass,Dirichlet.Vector.mass]
  exact Finset.sum_congr rfl fun i _ =>
    (T.line i).insert_mass (T.opened ho i).per hb (Dirichlet.Vector.extract i v)

lemma assemble_cost (ho : T.base.Opened U) (hb : b ∈ Icc 0 T.P)
    (v : Dirichlet.Vector.domain d (T.base.slit U b)) :
    ‖T.gradient U (T.assemble ho hb v)‖^2 =
      ‖Dirichlet.Vector.gradient d (T.base.slit U b) v‖^2 := by
  rw [T.cost,Dirichlet.Vector.cost]
  exact Finset.sum_congr rfl fun i _ =>
    (T.line i).insert_cost (T.opened ho i).per hb (Dirichlet.Vector.extract i v)

def rolled (ho : T.base.Opened U) (hb : b ∈ Icc 0 T.P) :
    Dirichlet.Vector.domain d (T.base.slit U b) →ₗᵢ[ℂ] T.domain U where
  toLinearMap := T.assemble ho hb
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (T.assemble_mass ho hb v)

lemma onto (ho : T.base.Opened U) (hb : b ∈ Icc 0 T.P) (hz : ∀ y, (b,y) ∉ U) :
    Function.Surjective (T.rolled ho hb) := by
  intro u
  let v (i : Fin d) : Domain (T.base.slit U b) :=
    ((T.line i).equivalence (T.opened ho i) hb hz).symm (T.extract i u)
  refine ⟨⟨WithLp.toLp 2 fun i => (v i).val,fun i => (v i).property⟩,?_⟩
  apply Subtype.ext
  ext i : 1
  exact congrArg Subtype.val
    (((T.line i).equivalence (T.opened ho i) hb hz).apply_symm_apply (T.extract i u))

def correspondence (ho : T.base.Opened U) (hb : b ∈ Icc 0 T.P) (hz : ∀ y, (b,y) ∉ U) :
    Dirichlet.Vector.domain d (T.base.slit U b) ≃ₗᵢ[ℂ] T.domain U :=
  LinearIsometryEquiv.ofSurjective (T.rolled ho hb) (T.onto ho hb hz)

theorem correspondence_energy (ho : T.base.Opened U) (hb : b ∈ Icc 0 T.P)
    (hz : ∀ y, (b,y) ∉ U) (v : Dirichlet.Vector.domain d (T.base.slit U b)) :
    ‖T.gradient U (T.correspondence ho hb hz v)‖^2 =
      ‖Dirichlet.Vector.gradient d (T.base.slit U b) v‖^2 :=
  T.assemble_cost ho hb v

theorem upper_seam (ho : T.base.Opened U) (hb : b ∈ Icc 0 T.P) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    T.level U j ≤ Dirichlet.eigen (T.base.slit U b) (index d j) := by
  obtain ⟨hp,R,hr,he⟩ := Dirichlet.Vector.upper (T.base.valid ho hb) hd hj
  change Coeff j →ₗ[ℂ] Dirichlet.Vector.domain d (T.base.slit U b) at R
  apply (T.model U).minmax
  refine ⟨hp,(T.assemble ho hb).comp R,?_,?_⟩
  · intro x y heq
    exact hr ((T.rolled ho hb).injective heq)
  · intro x
    change ‖T.gradient U (T.assemble ho hb (R x))‖^2 ≤
      Dirichlet.eigen (T.base.slit U b) (index d j) * ‖T.assemble ho hb (R x)‖^2
    rw [T.assemble_cost,T.assemble_mass]
    exact he x

theorem exact_seam (ho : T.base.Opened U) (hb : b ∈ Icc 0 T.P) (hz : ∀ y, (b,y) ∉ U)
    (hd : 1 ≤ d) (hj : 1 ≤ j) :
    T.level U j = Dirichlet.eigen (T.base.slit U b) (index d j) := by
  refine le_antisymm (T.upper_seam ho hb hd hj) ?_
  obtain ⟨i,hi⟩ := T.row ho hd hj
  exact ((T.line i).gap_bound (T.opened ho i) hb hz _).trans hi

end Twist

namespace Holonomy
variable {b : ℝ} {U : Region} {d j : ℕ} (c : Deck)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (R : X ≃ₗᵢ[ℂ] X) (h : Module.finrank ℂ X = d)

theorem exact_seam (ho : c.Opened U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U)
    (hd : 1 ≤ d) (hj : 1 ≤ j) :
    (model c R h).level U j = Dirichlet.eigen (c.slit U b) (index d j) :=
  (model c R h).exact_seam (c.periodic_bundle ho (Classical.choice (frame R h)).α) hb hz hd hj

end Holonomy
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Twist.correspondence_energy
#print axioms FlatContainers.Plane.Roll.Twist.upper_seam
#print axioms FlatContainers.Plane.Roll.Twist.exact_seam
#print axioms FlatContainers.Plane.Roll.Holonomy.exact_seam
