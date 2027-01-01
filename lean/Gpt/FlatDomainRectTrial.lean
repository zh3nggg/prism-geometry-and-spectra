import Gpt.FlatDomainRectLattice
import Gpt.FlatDomainRectScale

/-!
Arbitrary finite mode sets on an area-one rectangle. The two
coordinate energies are separately diagonal even after stretching.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}
open _root_.FlatContainers.Plane.Dirichlet.TwoShapes.Lattice

lemma row_test (p : PairN) (v : Domain (square 1)) (l : Fin 2) :
    ⟪G (square 1) (Box.wave p) l,G (square 1) v l⟫_ℂ =
      ((Box.omega p l ^ 2:ℝ):ℂ) * ⟪(Box.wave p).val,v.val⟫_ℂ := by
  have hc : Continuous (fun z : H × K => z.2 l) :=
    (PiLp.continuous_apply 2 _ l).comp continuous_snd
  have hl : Continuous (fun z : H × K => ⟪G (square 1) (Box.wave p) l,z.2 l⟫_ℂ) :=
    continuous_const.inner hc
  have hr : Continuous (fun z : H × K =>
      ((Box.omega p l ^ 2:ℝ):ℂ) * ⟪(Box.wave p).val,z.1⟫_ℂ) :=
    continuous_const.mul (continuous_const.inner continuous_fst)
  have hv : (v.val,G (square 1) v) ∈ closure (test ℂ volume axes (square 1) : Set (H × K)) :=
    grad_mem v
  have h := closure_minimal (s := (test ℂ volume axes (square 1) : Set (H × K)))
    (t := {z : H × K | ⟪G (square 1) (Box.wave p) l,z.2 l⟫_ℂ =
      ((Box.omega p l ^ 2:ℝ):ℂ) * ⟪(Box.wave p).val,z.1⟫_ℂ})
    (fun z hz => Box.test_eq p (t := z) hz l) (isClosed_eq hl hr) hv
  exact h

def label (A : Finset PairN) (i : Fin A.card) := (A.equivFin.symm i).val

lemma label_mem (A : Finset PairN) (i : Fin A.card) : label A i ∈ A :=
  (A.equivFin.symm i).property

lemma distinct (A : Finset PairN) : Function.Injective (label A) :=
  fun _ _ he => A.equivFin.symm.injective (Subtype.ext he)

def basis (A : Finset PairN) (i : Fin A.card) := Box.wave (label A i)

variable {A : Finset PairN}

lemma gram (hp : ∀ p ∈ A, Box.positive p) (i l : Fin A.card) :
    ⟪(basis A i).val,(basis A l).val⟫_ℂ = if i = l then 1 else 0 := by
  rw [basis,basis,Box.gram (hp _ (label_mem A i)) (hp _ (label_mem A l))]
  simp only [(distinct A).eq_iff]

lemma ortho (hp : ∀ p ∈ A, Box.positive p) (x : Coeff A.card) :
    ‖combine (basis A) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(Domain (square 1)).subtype (∑ i, x i • basis A i)‖^2 = _
  rw [map_sum,EuclideanSpace.norm_sq_eq]
  simp only [map_smul]
  have h := Box.diagonal (fun i => (basis A i).val) (fun _ => 1)
    (fun i l => by rw [gram hp,Complex.ofReal_one]) x
  simpa only [one_mul] using! h

def partialMap (l : Fin 2) : Domain (square 1) →ₗ[ℂ] H where
  toFun u := G (square 1) u l
  map_add' u v := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

lemma rows (hp : ∀ p ∈ A, Box.positive p) (x : Coeff A.card) (l : Fin 2) :
    ‖G (square 1) (combine (basis A) x) l‖^2 =
      ∑ i, (Box.omega (label A i) l)^2*‖x i‖^2 := by
  change ‖partialMap l (∑ i, x i • basis A i)‖^2 = _
  rw [map_sum]
  simp only [map_smul]
  refine Box.diagonal (fun i => partialMap l (basis A i))
    (fun i => (Box.omega (label A i) l)^2) ?_ x
  intro i r
  have hh := row_test (label A i) (basis A r) l
  change ⟪partialMap l (basis A i),partialMap l (basis A r)⟫_ℂ =
    ((Box.omega (label A i) l ^ 2:ℝ):ℂ) * ⟪(basis A i).val,(basis A r).val⟫_ℂ at hh
  rw [hh,gram hp]
  split <;> simp

def price (t : ℝ) (p : PairN) :=
  (t^2)⁻¹*(Box.omega p 0)^2+t^2*(Box.omega p 1)^2

lemma diagonal (h : 0 < t) (hp : ∀ p ∈ A, Box.positive p) (x : Coeff A.card) :
    ‖G (rectangle t) (transport h (combine (basis A) x))‖^2 =
      ∑ i, price t (label A i)*‖x i‖^2 := by
  rw [derivative,rows hp,rows hp,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by unfold price; ring)

theorem trials (h : 0 < t) (hj : 1 ≤ j) {B : ℝ} (hb : 0 ≤ B)
    {g : PairN → ℕ} (hs : Supply g j n) (he : ∀ p, g p ≤ n → price t p ≤ B) :
    eigen (rectangle t) j ≤ B := by
  obtain ⟨A,hA,hp⟩ := hs
  have hp' : ∀ p ∈ A, Box.positive p := fun p h => (hp p h).1
  let R := (transport h).comp (combine (basis A))
  have hr (x : Coeff A.card) : ‖R x‖ = ‖x‖ :=
    (norm h _).trans (ortho hp' x)
  refine (Endpoint.S.mono (unit h).toBody hj hA).trans ?_
  apply (form (rectangle t)).minmax
  refine ⟨hb,R,?_,?_⟩
  · intro x y heq
    have hh := hr (x-y)
    have hxy : R x = R y := heq
    rw [map_sub,hxy,sub_self,norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp hh.symm)
  · intro x
    change ‖G (rectangle t) (transport h (combine (basis A) x))‖^2 ≤ B * ‖R x‖^2
    rw [diagonal h hp',hr,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (he _ (hp _ (label_mem A i)).2) (sq_nonneg _))

end FlatContainers.Plane.Dirichlet.TwoShapes
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.row_test
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.diagonal
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.trials
