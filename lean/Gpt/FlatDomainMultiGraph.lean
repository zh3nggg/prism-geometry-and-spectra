import Gpt.FlatDomainTurnSize
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
The trivial complex bundle in the plane. A smooth test section
is a finite list of smooth scalar test functions with compact
support in the open set. The test pairs are closed simultaneously
in the wave and gradient norms for the whole section.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Vector
open Real MeasureTheory Set Filter Variational Sob Metric Envelope
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j d n : ℕ} {a t E : ℝ}

abbrev Waves (d : ℕ) := PiLp 2 (fun _ : Fin d => H)
abbrev Derivatives (d : ℕ) := PiLp 2 (fun _ : Fin d => K)

def tests (d : ℕ) (U : Region) : Set (Waves d × Derivatives d) :=
  {p | ∀ i, (p.1 i,p.2 i) ∈ test ℂ volume axes U}

def domain (d : ℕ) (U : Region) : Submodule ℂ (Waves d) where
  carrier := {u | ∀ i, u i ∈ Domain U}
  zero_mem' := fun _ => (Domain U).zero_mem
  add_mem' hu hv i := (Domain U).add_mem (hu i) (hv i)
  smul_mem' c _ hu i := (Domain U).smul_mem c (hu i)

def extract (i : Fin d) : domain d U →ₗ[ℂ] Domain U where
  toFun u := ⟨u.val i,u.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gradient (d : ℕ) (U : Region) : domain d U →ₗ[ℂ] Derivatives d where
  toFun u := WithLp.toLp 2 (fun i => G U (extract i u))
  map_add' u v := by
    ext i : 1
    change G U (extract i (u+v)) = G U (extract i u) + G U (extract i v)
    rw [map_add,map_add]
  map_smul' a u := by
    ext i : 1
    change G U (extract i (a • u)) = a • G U (extract i u)
    rw [map_smul,map_smul]

def model (d : ℕ) (U : Region) : Form (Waves d) (Derivatives d) :=
  ⟨domain d U,gradient d U⟩

def level (d : ℕ) (U : Region) (j : ℕ) := (model d U).level j

theorem by_row {p : Waves d × Derivatives d} : p ∈ closure (tests d U) ↔
    ∀ i, (p.1 i,p.2 i) ∈ graph ℂ volume axes U := by
  constructor
  · intro hp i
    have hc : Continuous (fun t : Waves d × Derivatives d => (t.1 i,t.2 i)) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst).prodMk
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
    have hclosed : IsClosed (graph ℂ volume axes U : Set (H × K)) :=
      (test ℂ volume axes U).isClosed_topologicalClosure
    exact closure_minimal (s := tests d U)
      (t := (fun t : Waves d × Derivatives d => (t.1 i,t.2 i)) ⁻¹'
        (graph ℂ volume axes U : Set (H × K)))
      (fun _ h => test_le (h i)) (hclosed.preimage hc) hp
  · intro hp
    have hs (i : Fin d) := mem_closure_iff_seq_limit.mp
      (show (p.1 i,p.2 i) ∈ closure (test ℂ volume axes U : Set (H × K)) from hp i)
    choose u hu hl using hs
    let r (n : ℕ) : Waves d × Derivatives d :=
      (WithLp.toLp 2 (fun i => (u i n).1),WithLp.toLp 2 (fun i => (u i n).2))
    refine mem_closure_iff_seq_limit.mpr ⟨r,fun n i => hu i n,?_⟩
    have h1 : Tendsto (fun n => (r n).1) atTop (𝓝 p.1) :=
      ((PiLp.continuous_toLp 2 _).tendsto _).comp
        (tendsto_pi_nhds.mpr fun i => (continuous_fst.tendsto _).comp (hl i))
    have h2 : Tendsto (fun n => (r n).2) atTop (𝓝 p.2) :=
      ((PiLp.continuous_toLp 2 _).tendsto _).comp
        (tendsto_pi_nhds.mpr fun i => (continuous_snd.tendsto _).comp (hl i))
    exact h1.prodMk_nhds h2

theorem realization {u : Waves d} {g : Derivatives d} :
    (u,g) ∈ closure (tests d U) ↔ ∃ hu : u ∈ domain d U, gradient d U ⟨u,hu⟩ = g := by
  rw [by_row]
  constructor
  · intro h
    have hu : u ∈ domain d U := fun i => dom_iff.mpr ⟨_,h i⟩
    refine ⟨hu,?_⟩
    ext i : 1
    exact grad_eq (u := extract i (⟨u,hu⟩ : domain d U)) (h i)
  · rintro ⟨hu,rfl⟩ i
    exact grad_mem (extract i (⟨u,hu⟩ : domain d U))

theorem mass (u : domain d U) : ‖u‖^2 = ∑ i, ‖extract i u‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ u.val

theorem cost (u : domain d U) : ‖gradient d U u‖^2 = ∑ i, ‖G U (extract i u)‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ (gradient d U u)

end FlatContainers.Plane.Dirichlet.Vector
#print axioms FlatContainers.Plane.Dirichlet.Vector.by_row
#print axioms FlatContainers.Plane.Dirichlet.Vector.realization
end


/-!
Derive the multiplicity law from min-max itself. For the upper
bound, use all scalar columns up to the ceiling index in each
component. For the lower bound, project each row onto the scalar
modes through the proposed Rayleigh threshold.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Vector
open Real MeasureTheory Set Filter Variational Sob Metric Envelope
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j d n : ℕ} {a t E : ℝ}

lemma index_iff (hd : 1 ≤ d) (hj : 1 ≤ j) :
    index d j ≤ n ↔ j ≤ d*n := by
  have hh : (j-1)/d < n ↔ j-1 < n*d := Nat.div_lt_iff_lt_mul hd
  rw [index,mul_comm d]
  omega

lemma dimension (d n : ℕ) : Module.finrank ℂ (Fin d → Coeff n) = d*n := by
  simp [Module.finrank_pi_fintype,Coeff]

def build (d : ℕ) (b : Block U n t) : (Fin d → Coeff n) →ₗ[ℂ] domain d U where
  toFun x := ⟨WithLp.toLp 2 (fun i => (b.R (x i)).val),fun i => (b.R (x i)).property⟩
  map_add' x y := by
    apply Subtype.ext
    ext i : 1
    change (b.R (x i+y i)).val = (b.R (x i)).val + (b.R (y i)).val
    rw [map_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    ext i : 1
    change (b.R (c • x i)).val = c • (b.R (x i)).val
    rw [map_smul]
    rfl

lemma extract_build (b : Block U n t) (x : Fin d → Coeff n) (i : Fin d) :
    extract i (build d b x) = b.R (x i) := rfl

lemma injective (b : Block U n t) (d : ℕ) : Function.Injective (build d b) := by
  intro x y he
  funext i
  have hh := congrArg (extract i) he
  rw [extract_build,extract_build] at hh
  have hn := b.norm (x i-y i)
  rw [map_sub,hh,sub_self,norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)

lemma bound (b : Block U n t) (x : Fin d → Coeff n) :
    ‖gradient d U (build d b x)‖^2 ≤ t * ‖build d b x‖^2 := by
  rw [cost,mass,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => b.upper (x i))

lemma upper (hu : Body U) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    eigen U (index d j) ∈ (model d U).admissible j := by
  let m := index d j
  have hh : j ≤ d*m := (index_iff hd hj).mp le_rfl
  let Q : (Coeff j × Coeff (d*m-j)) ≃ₗ[ℂ] (Fin d → Coeff m) :=
    LinearEquiv.ofFinrankEq (Coeff j × Coeff (d*m-j)) (Fin d → Coeff m) (by
      rw [Module.finrank_prod,dimension]
      simp only [Coeff,finrank_euclideanSpace_fin]
      omega)
  let T := Q.toLinearMap.comp (LinearMap.inl ℂ (Coeff j) (Coeff (d*m-j)))
  have ht : Function.Injective T := by
    intro x y he
    have hh : (x,(0:Coeff (d*m-j))) = (y,0) := Q.injective he
    exact congrArg Prod.fst hh
  obtain ⟨v,_⟩ := initial hu m
  let b := v.block hu le_rfl
  exact ⟨nonneg hu _,(build d b).comp T,(injective b d).comp ht,fun x => bound b (T x)⟩

def readings (d : ℕ) (b : Block U n t) : domain d U →ₗ[ℂ] (Fin d → Coeff n) :=
  LinearMap.pi (fun i => b.probe.comp (extract i))

lemma detect (b : Block U n t) (hb : t < eigen U (n+1)) (u : domain d U)
    (hu : readings d b u = 0) (hn : ‖u‖ = 1) :
    t*‖u‖^2 < ‖gradient d U u‖^2 := by
  have hz (i : Fin d) : b.probe (extract i u) = 0 := congrFun hu i
  have he : ∃ i, extract i u ≠ 0 := by
    by_contra! h
    have h0 := mass u
    simp [hn,h] at h0
  obtain ⟨i,hi⟩ := he
  rw [mass,cost,Finset.mul_sum]
  exact Finset.sum_lt_sum (fun l _ => b.lower hb (hz l))
    ⟨i,Finset.mem_univ _,b.coercive hb (hz i) hi⟩

lemma lower (hu : Body U) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (ha : a ∈ (model d U).admissible j) : eigen U (index d j) ≤ a := by
  by_contra! hh
  let m := number U a
  have hm : d*m < j := lt_of_not_ge (fun h => hh.not_ge
    ((rank hu (Nat.succ_pos _)).mp ((index_iff hd hj).mpr h)))
  obtain ⟨b⟩ := (finite_below compactness).block (spans compactness) hu.toRegular a
  obtain ⟨_,R,hr,he⟩ := ha
  have hr' : Module.finrank ℂ (Fin d → Coeff m) < Module.finrank ℂ (Coeff j) := by
    rw [dimension]
    simpa [Coeff] using hm
  obtain ⟨x,hx,h1⟩ := Direct.kernel_unit (X := domain d U) R hr (readings d b) hr'
  exact (detect b ((finite_below compactness).next hu a) (R x) hx h1).not_ge (he x)

theorem repeated (hu : Body U) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    level d U j = eigen U (index d j) :=
  le_antisymm ((model d U).minmax (upper hu hd hj))
    (le_csInf ⟨_,upper hu hd hj⟩ (fun _ ha => lower hu hd hj ha))

theorem count (hu : Body U) (hd : 1 ≤ d) (hj : 1 ≤ j) (t : ℝ) :
    j ≤ d*number U t ↔ level d U j ≤ t := by
  rw [repeated hu hd hj,← rank hu (show 1 ≤ index d j from Nat.succ_pos _),index_iff hd hj]

end FlatContainers.Plane.Dirichlet.Vector
#print axioms FlatContainers.Plane.Dirichlet.Vector.upper
#print axioms FlatContainers.Plane.Dirichlet.Vector.lower
#print axioms FlatContainers.Plane.Dirichlet.Vector.repeated
#print axioms FlatContainers.Plane.Dirichlet.Vector.count
end
