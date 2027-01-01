import Gpt.FlatDomainCylOrder

/-!
Arbitrary finite rank in a unitary eigenbasis of the deck generator.
Different characters in different rows are allowed. The domain is
the closure of the finite vector test graph.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

structure Twist (d : ℕ) where
  P : ℝ
  pos : 0 < P
  α : Fin d → Phase

namespace Twist

variable {U : Region} {j d n : ℕ} {a t E : ℝ} (T : Twist d)

def base : Deck := ⟨T.P,T.pos,1,norm_one⟩
def line (i : Fin d) : Deck := T.base.phaseTwist (T.α i)

abbrev Waves := Dirichlet.Vector.Waves
abbrev Derivatives := Dirichlet.Vector.Derivatives

def tests (U : Region) : Set (Waves d × Derivatives d) :=
  {p | ∀ i, (p.1 i,p.2 i) ∈ (T.line i).tests U}

def domain (U : Region) : Submodule ℂ (Waves d) where
  carrier := {u | ∀ i, u i ∈ (T.line i).space U}
  zero_mem' := fun i => ((T.line i).space U).zero_mem
  add_mem' hu hv i := ((T.line i).space U).add_mem (hu i) (hv i)
  smul_mem' c _ hu i := ((T.line i).space U).smul_mem c (hu i)

def extract (i : Fin d) : T.domain U →ₗ[ℂ] (T.line i).space U where
  toFun u := ⟨u.val i,u.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gradient (U : Region) : T.domain U →ₗ[ℂ] Derivatives d where
  toFun u := WithLp.toLp 2 (fun i => (T.line i).grad U (T.extract i u))
  map_add' u v := by
    ext i : 1
    change (T.line i).grad U (T.extract i (u+v)) =
      (T.line i).grad U (T.extract i u) + (T.line i).grad U (T.extract i v)
    rw [map_add,map_add]
  map_smul' a u := by
    ext i : 1
    change (T.line i).grad U (T.extract i (a • u)) = a • (T.line i).grad U (T.extract i u)
    rw [map_smul,map_smul]

def model (U : Region) : Form (Waves d) (Derivatives d) :=
  ⟨T.domain U,T.gradient U⟩

def level (U : Region) (j : ℕ) := (T.model U).level j

theorem by_row {p : Waves d × Derivatives d} : p ∈ closure (T.tests U) ↔
    ∀ i, (p.1 i,p.2 i) ∈ (T.line i).closed U := by
  constructor
  · intro hp i
    have hc : Continuous (fun t : Waves d × Derivatives d => (t.1 i,t.2 i)) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst).prodMk
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
    have hclosed : IsClosed ((T.line i).closed U : Set (H × K)) :=
      ((T.line i).tests U).isClosed_topologicalClosure
    exact closure_minimal (s := T.tests U)
      (t := (fun t : Waves d × Derivatives d => (t.1 i,t.2 i)) ⁻¹'
        ((T.line i).closed U : Set (H × K)))
      (fun _ h => (T.line i).includes (h i)) (hclosed.preimage hc) hp
  · intro hp
    have hs (i : Fin d) := mem_closure_iff_seq_limit.mp
      (show (p.1 i,p.2 i) ∈ closure ((T.line i).tests U : Set (H × K)) from hp i)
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
    (u,g) ∈ closure (T.tests U) ↔ ∃ hu : u ∈ T.domain U, T.gradient U ⟨u,hu⟩ = g := by
  rw [by_row]
  constructor
  · intro h
    have hu : u ∈ T.domain U := fun i => dom_iff.mpr ⟨_,h i⟩
    refine ⟨hu,?_⟩
    ext i : 1
    exact (T.line i).grad_eq (v := T.extract i (⟨u,hu⟩ : T.domain U)) (h i)
  · rintro ⟨hu,rfl⟩ i
    exact (T.line i).grad_mem (T.extract i (⟨u,hu⟩ : T.domain U))

theorem mass (u : T.domain U) : ‖u‖^2 = ∑ i, ‖T.extract i u‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ u.val

theorem cost (u : T.domain U) : ‖T.gradient U u‖^2 = ∑ i, ‖(T.line i).grad U (T.extract i u)‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ (T.gradient U u)

end Twist
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Twist.by_row
#print axioms FlatContainers.Plane.Roll.Twist.realization
end


/-!
Trial spaces lift from the open slit in all rows. Compactness on each
line gives compactness of the entire section. The finite family of
rows can be selected simultaneously by successive subsequences.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Twist
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j d n : ℕ} {a t E : ℝ} (T : Twist d)

lemma opened (ho : T.base.Opened U) (i : Fin d) : (T.line i).Opened U :=
  T.base.phase_open ho (T.α i)

lemma inclusion (ho : T.base.Opened U) :
    Dirichlet.Vector.domain d (T.base.slit U 0) ≤ T.domain U :=
  fun _ hu i => Submodule.map_mono ((T.line i).slit_inclusion (T.opened ho i).per) (hu i)

def inject (ho : T.base.Opened U) :
    Dirichlet.Vector.domain d (T.base.slit U 0) →ₗ[ℂ] T.domain U :=
  Submodule.inclusion (T.inclusion ho)

lemma injection_energy (ho : T.base.Opened U) (u : Dirichlet.Vector.domain d (T.base.slit U 0)) :
    T.gradient U (T.inject ho u) = Dirichlet.Vector.gradient d (T.base.slit U 0) u := by
  ext i : 1
  change (T.line i).grad U (T.extract i (T.inject ho u)) = G (T.base.slit U 0)
    (Dirichlet.Vector.extract i u)
  exact (T.line i).grad_eq ((T.line i).slit_inclusion (T.opened ho i).per
    (Sob.grad_mem (Dirichlet.Vector.extract i u)))

lemma trials (ho : T.base.Opened U) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    Dirichlet.eigen (T.base.slit U 0) (index d j) ∈ (T.model U).admissible j := by
  obtain ⟨hp,R,hr,he⟩ := Dirichlet.Vector.upper ho.base hd hj
  change Coeff j →ₗ[ℂ] Dirichlet.Vector.domain d (T.base.slit U 0) at R
  refine ⟨hp,(T.inject ho).comp R,?_,?_⟩
  · intro x y heq
    exact hr (Subtype.ext (congrArg (fun z : T.domain U => z.val) heq))
  · intro x
    change ‖T.gradient U (T.inject ho (R x))‖^2 ≤
      Dirichlet.eigen (T.base.slit U 0) (index d j) * ‖T.inject ho (R x)‖^2
    rw [T.injection_energy]
    exact he x

theorem reverse (ho : T.base.Opened U) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    T.level U j ≤ Dirichlet.Vector.level d (T.base.slit U 0) j := by
  rw [Dirichlet.Vector.repeated ho.base hd hj]
  exact (T.model U).minmax (T.trials ho hd hj)

lemma wave_bound (u : T.domain U) (hu : ‖u.val‖ ≤ 1) (i : Fin d) : ‖(T.extract i u).val‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  have hh : ‖u‖^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [T.mass] at hh
  exact (Finset.single_le_sum (f := fun i => ‖T.extract i u‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans hh

lemma grad_bound (u : T.domain U) (hu : ‖T.gradient U u‖^2 ≤ t) (i : Fin d) :
    ‖(T.line i).grad U (T.extract i u)‖^2 ≤ t := by
  rw [T.cost] at hu
  exact (Finset.single_le_sum (f := fun i => ‖(T.line i).grad U (T.extract i u)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans hu

lemma select (ho : T.base.Opened U) (u : ℕ → T.domain U) (C : ℝ)
    (hw : ∀ m, ‖(u m).val‖ ≤ 1) (hg : ∀ m, ‖T.gradient U (u m)‖^2 ≤ C) (A : Finset (Fin d)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ A, CauchySeq (fun m => (u (φ m)).val i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i A _ ih =>
    obtain ⟨φ,hφ,h⟩ := ih
    obtain ⟨ψ,hψ,h'⟩ := (T.line i).rellich (T.opened ho i)
      (fun m => T.extract i (u (φ m))) C
      (fun m => T.wave_bound _ (hw _) i) (fun m => T.grad_bound _ (hg _) i)
    refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact h'
    · exact (h k hk).comp_tendsto hψ.tendsto_atTop

theorem compact (ho : T.base.Opened U) (hd : 1 ≤ d) : (T.model U).CompactGraph := by
  constructor
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact ⟨0,le_rfl,0,fun _ _ _ => Subsingleton.elim _ _,by simp⟩
    · exact ⟨_,T.trials ho hd hj⟩
  · have he : ((T.model U).link.range : Set (Waves d × Derivatives d)) =
        closure (T.tests U) := by
      ext p
      constructor
      · rintro ⟨u,rfl⟩
        exact (T.realization (U := U)).mpr ⟨u.property,rfl⟩
      · rcases p with ⟨u,g⟩
        intro h
        obtain ⟨hu,hh⟩ := T.realization.mp h
        exact ⟨⟨u,hu⟩,Prod.ext rfl hh⟩
    rw [he]
    exact isClosed_closure
  · intro u C hw hg
    change ℕ → T.domain U at u
    obtain ⟨φ,hφ,h⟩ := T.select ho u C hw hg Finset.univ
    choose w hw' using fun i => cauchySeq_tendsto_of_complete (h i (Finset.mem_univ _))
    exact ⟨φ,hφ,(((PiLp.continuous_toLp 2 _).tendsto _).comp
      (tendsto_pi_nhds.mpr hw')).cauchySeq⟩

end FlatContainers.Plane.Roll.Twist
#print axioms FlatContainers.Plane.Roll.Twist.reverse
#print axioms FlatContainers.Plane.Roll.Twist.compact
end


/-!
Project each row of a vector trial onto its own first n-1 modes.
The rows need not share either the phase or the eigenvectors.
-/
noncomputable section
namespace FlatContainers.Variational.Form.Flag
open Real MeasureTheory Set Filter Sob Plane.Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace X] {n : ℕ} {T : Form X Y} (b : T.Flag n)

def probe : T.domain →ₗ[ℂ] Coeff n :=
  b.basis.toContinuousLinearMap.adjoint.toLinearMap.comp T.domain.subtype

lemma perpendicular {u : T.domain} (h : b.probe u = 0) : u ∈ b.B.rangeᗮ := by
  apply (b.B.range.mem_orthogonal u).mpr
  rintro _ ⟨x,rfl⟩
  change ⟪b.basis.toContinuousLinearMap x,u.val⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪x,b.probe u⟫_ℂ = 0
  rw [h,inner_zero_right]

lemma excludes (h : T.CompactGraph) (hb : b.lower) {u : T.domain} (hu : b.probe u = 0) :
    T.level (n+1)*‖u‖^2 ≤ ‖T.gradient u‖^2 := by
  by_cases hn : u = 0
  · simp [hn]
  obtain ⟨v,hv,h1,he⟩ := Sob.Direct.normalize T.gradient _ (b.perpendicular hu) hn
  have ht := hb v hv
  rw [h1,one_pow,mul_one] at ht
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn))).mp
  rw [← he]
  exact T.minmax (b.adjoin_price v h hv h1 ht)

end FlatContainers.Variational.Form.Flag

namespace FlatContainers.Plane.Roll.Twist
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

variable {U : Region} {j d n : ℕ} {a t E : ℝ} (T : Twist d)

def read (b : ∀ i, ((T.line i).form U).Flag n) :
    T.domain U →ₗ[ℂ] (Fin d → Coeff n) :=
  LinearMap.pi fun i => (b i).probe.comp (T.extract i)

lemma detect (ho : T.base.Opened U) (b : ∀ i, ((T.line i).form U).Flag n)
    (hb : ∀ i, (b i).lower) (u : T.domain U) (hu : T.read b u = 0)
    (h : ∀ i, t ≤ (T.line i).eigen U (n+1)) :
    t*‖u‖^2 ≤ ‖T.gradient U u‖^2 := by
  have hz (i : Fin d) : (b i).probe (T.extract i u) = 0 := congrFun hu i
  rw [mass,cost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)).trans
    ((b i).excludes ((T.line i).compact (T.opened ho i)) (hb i) (hz i))

theorem bound (ho : T.base.Opened U) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hlt : d*n < j) (h : ∀ i, t ≤ (T.line i).eigen U (n+1)) :
    t ≤ T.level U j := by
  apply le_csInf ⟨_,T.trials ho hd hj⟩
  rintro a ⟨_,R,hr,he⟩
  choose b hb using fun i => (T.line i).initial (T.opened ho i) n
  have hr' : Module.finrank ℂ (Fin d → Coeff n) < Module.finrank ℂ (Coeff j) := by
    rw [Dirichlet.Vector.dimension]
    simpa [Coeff] using hlt
  change Coeff j →ₗ[ℂ] T.domain U at R
  obtain ⟨x,hx,h1⟩ := Sob.Direct.kernel_unit (X := T.domain U) R hr (T.read b) hr'
  have hh : t*‖R x‖^2 ≤ a*‖R x‖^2 :=
    (T.detect ho b hb (R x) hx h).trans (he x)
  rwa [h1,one_pow,mul_one,mul_one] at hh

theorem row (ho : T.base.Opened U) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    ∃ i, (T.line i).eigen U (index d j) ≤ T.level U j := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun i => (T.line i).eigen U (index d j))
    ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  let m := (j-1)/d
  have hm : d*m < j := lt_of_not_ge (fun h => by
    have hh := (Dirichlet.Vector.index_iff hd hj).mpr h
    exact (Nat.not_succ_le_self m) hh)
  exact ⟨i,T.bound ho hd hj hm (fun k => hi k (Finset.mem_univ _))⟩

end FlatContainers.Plane.Roll.Twist
#print axioms FlatContainers.Variational.Form.Flag.excludes
#print axioms FlatContainers.Plane.Roll.Twist.row
