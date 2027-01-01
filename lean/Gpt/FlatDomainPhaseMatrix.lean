import Gpt.FlatDomainPhaseRealize
import Gpt.FlatDomainCylHolonomy

/-!
The infimum in rank d is precisely the scalar minimum repeated d
times. A scalar phase in every row attains the infimum at the given
index. Other indices may use different scalar phases.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

open FlatContainers.Envelope
namespace Matrix
variable {c : Deck} {U : Region} {v : ℝ} {a : UnitPhase} {d n j : ℕ}

def copies (c : Deck) (a : UnitPhase) (d : ℕ) := c.bundle (fun _ : Fin d => a)

def stack (d : ℕ) (B : Coeff n →ₗ[ℂ] (c.phaseTwist a).space U) :
    (Fin d → Coeff n) →ₗ[ℂ] (copies c a d).domain U where
  toFun x := ⟨WithLp.toLp 2 (fun i => (B (x i)).val),fun i => (B (x i)).property⟩
  map_add' x y := by
    apply Subtype.ext
    ext i : 1
    change (B (x i+y i)).val = (B (x i)).val + (B (y i)).val
    rw [map_add]
    rfl
  map_smul' t x := by
    apply Subtype.ext
    ext i : 1
    change (B (t • x i)).val = t • (B (x i)).val
    rw [map_smul]
    rfl

lemma stack_inj (B : Coeff n →ₗ[ℂ] (c.phaseTwist a).space U) (hb : Function.Injective B) :
    Function.Injective (stack d B) := by
  intro x y he
  funext i
  exact hb (congrArg ((copies c a d).extract i) he)

lemma upper (ho : c.Opened U) (a : UnitPhase) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    (copies c a d).level U j ≤ (c.phaseTwist a).eigen U (index d j) := by
  let m := index d j
  have hh : j ≤ d*m := (Dirichlet.Vector.index_iff hd hj).mp le_rfl
  let Q : (Coeff j × Coeff (d*m-j)) ≃ₗ[ℂ] (Fin d → Coeff m) :=
    LinearEquiv.ofFinrankEq (Coeff j × Coeff (d*m-j)) (Fin d → Coeff m) (by
      rw [Module.finrank_prod,Dirichlet.Vector.dimension]
      simp only [Coeff,finrank_euclideanSpace_fin]
      omega)
  let T := Q.toLinearMap.comp (LinearMap.inl ℂ (Coeff j) (Coeff (d*m-j)))
  have ht : Function.Injective T := by
    intro x y he
    have hh : (x,(0:Coeff (d*m-j))) = (y,0) := Q.injective he
    exact congrArg Prod.fst hh
  obtain ⟨he,B,hb,hg⟩ := attained ((c.phaseTwist a).compact (c.phase_open ho a)) m
  change Coeff m →ₗ[ℂ] (c.phaseTwist a).space U at B
  apply ((copies c a d).model U).minmax
  refine ⟨he,(stack d B).comp T,(stack_inj B hb).comp ht,?_⟩
  intro x
  change ‖(copies c a d).gradient U (stack d B (T x))‖^2 ≤
    (c.phaseTwist a).eigen U m * ‖stack d B (T x)‖^2
  rw [Twist.mass,Twist.cost,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hg (T x i))

lemma row (ho : c.Opened U) (hv : 0 < v) (hd : 1 ≤ d)
    (b : Fin d → UnitPhase) (i : ℕ) :
    (envelope ho hv).z (i/d) ≤ v*(c.bundle b).level U (i+1) := by
  obtain ⟨j,hj⟩ := (c.bundle b).row (c.periodic_bundle ho b) hd (Nat.succ_pos i)
  exact ((lower_envelope ho hv).le (b j) (i/d)).trans (mul_le_mul_of_nonneg_left hj hv.le)

def available (c : Deck) (U : Region) (v : ℝ) (d : ℕ) : Set (ℕ → ℝ) :=
  {y | ∀ i, ∃ b : Fin d → UnitPhase, y i = v*(c.bundle b).level U (i+1)}

theorem exact_min (ho : c.Opened U) (hv : 0 < v) (hd : 1 ≤ d) :
    IsLeast (available c U v d) (fun i => (envelope ho hv).z (i/d)) := by
  constructor
  · intro i
    obtain ⟨b,hb⟩ := realized ho hv (i/d)
    refine ⟨fun _ => b,le_antisymm (row ho hv hd _ i) ?_⟩
    change v*(copies c b d).level U (i+1) ≤ (envelope ho hv).z (i/d)
    rw [← hb]
    exact mul_le_mul_of_nonneg_left (upper ho b hd (Nat.succ_pos i)) hv.le
  intro y hy i
  obtain ⟨b,hb⟩ := hy i
  rw [hb]
  exact row ho hv hd b i

theorem includes {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (c : Deck) (U : Region) (v : ℝ)
    (h : Module.finrank ℂ F = d) (A : ℕ → F ≃ₗᵢ[ℂ] F) :
    (fun i => v*(Holonomy.model c (A i) h).level U (i+1)) ∈ available c U v d :=
  fun i => ⟨(Classical.choice (Holonomy.frame (A i) h)).α,rfl⟩

end Matrix
end FlatContainers.Phase
#print axioms FlatContainers.Phase.Matrix.exact_min
#print axioms FlatContainers.Phase.Matrix.includes
