import Gpt.FlatDomainFKFirst
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
Select the successive minimizing modes coherently through all ranks.
The complement inequality at rank n is inherited by every vector
orthogonal to the first n columns, even at a multiple eigenvalue.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Expansion
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace ComplexConjugate

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {n i j : ℕ}

abbrev Stage (U : Region) (n : ℕ) :=
  {b : Initial U (prefixV (eigen U) n) // b.lower}

def Equation (U : Region) (i : ℕ) (u : Domain U) :=
  ∀ v, ⟪G U u,G U v⟫_ℂ = (eigen U (i+1) : ℂ) * ⟪u.val,v.val⟫_ℂ

theorem increment (hu : Body U) (s : Stage U n) :
    ∃ p : Domain U × Stage U (n+1), p.1 ∈ s.val.B.rangeᗮ ∧ ‖p.1‖ = 1 ∧
      Equation U n p.1 ∧ p.2.val.B = s.val.adjoin p.1 := by
  obtain ⟨a,ha⟩ := finite_trials volume axes hu.opens hu.inhabited (n+1)
  obtain ⟨w,hw,hw1,_⟩ := s.val.hit ha
  have hn : ∃ v ∈ s.val.B.rangeᗮ, v ≠ 0 := ⟨w,hw,by intro h; simp [h] at hw1⟩
  let : FiniteDimensional ℂ s.val.B.range := LinearMap.finiteDimensional_range s.val.B
  obtain ⟨u,hp,h1,hm,hv⟩ := next_mode (compactness U hu) s.val.B.range hn s.val.invariant
  have he := s.val.price hu s.property hp h1 hm
  have hw' : Equation U n u := by
    unfold Equation
    rw [← he]
    exact hv
  have hh : (s.val.extend u hp h1 hw').lower := by
    intro v hv'
    rw [← he]
    exact hm v (Submodule.orthogonal_le (s.val.nested u) hv')
  exact ⟨(u,⟨_,hh⟩),hp,h1,hw',rfl⟩

variable (hu : Body U)

def tower (hu : Body U) : (n : ℕ) → Stage U n
  | 0 => ⟨(Initial.zero (U := U)).choose,(Initial.zero (U := U)).choose_spec⟩
  | n+1 => (increment hu (tower hu n)).choose.2

def vector (i : ℕ) : Domain U := (increment hu (tower hu i)).choose.1

def wave (i : ℕ) : H := (vector hu i).val

lemma orth (i : ℕ) : vector hu i ∈ (tower hu i).val.B.rangeᗮ :=
  (increment hu (tower hu i)).choose_spec.1

lemma unit (i : ℕ) : ‖wave hu i‖ = 1 := (increment hu (tower hu i)).choose_spec.2.1

lemma modes (i : ℕ) : Equation U i (vector hu i) :=
  (increment hu (tower hu i)).choose_spec.2.2.1

lemma next (i : ℕ) :
    (tower hu (i+1)).val.B = (tower hu i).val.adjoin (vector hu i) := by
  rw [tower]
  exact (increment hu (tower hu i)).choose_spec.2.2.2

lemma nested : Monotone (fun i => (tower hu i).val.B.range) := by
  refine monotone_nat_of_le_succ (fun i => ?_)
  rw [next]
  exact Initial.nested _ _

lemma belongs (hi : i < j) : vector hu i ∈ (tower hu j).val.B.range := by
  apply nested hu (Nat.succ_le_of_lt hi)
  change vector hu i ∈ (tower hu (i+1)).val.B.range
  rw [next]
  let x : Coeff (i+1) :=
    WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (i+1) => ℂ) (fun _ => 0) 1)
  have he : Initial.head i x = 0 := by
    ext k : 1
    change Fin.snoc (α := fun _ : Fin (i+1) => ℂ) (fun _ => 0) (1:ℂ) k.castSucc = 0
    rw [Fin.snoc_castSucc]
  have ht : Initial.tail i x = 1 := Fin.snoc_last (α := fun _ : Fin (i+1) => ℂ)
    (1:ℂ) (fun _ => 0)
  refine ⟨x,?_⟩
  change (tower hu i).val.B (Initial.head i x) + Initial.tail i x • vector hu i = _
  rw [he,ht,map_zero,one_smul,zero_add]

lemma earlier (h : i < j) : ⟪wave hu i,wave hu j⟫_ℂ = 0 :=
  ((tower hu j).val.B.range.mem_orthogonal _).mp (orth hu j) _ (belongs hu h)

theorem orthonormal : Orthonormal ℂ (wave hu) := by
  refine ⟨unit hu,?_⟩
  intro i j h
  rcases lt_or_gt_of_ne h with h|h
  · exact earlier hu h
  · rw [← inner_conj_symm,earlier hu h,map_zero]

lemma complement (v : Domain U) (h : ∀ i < n, ⟪wave hu i,v.val⟫_ℂ = 0) :
    v ∈ (tower hu n).val.B.rangeᗮ := by
  induction n with
  | zero =>
    apply ((tower hu 0).val.B.range.mem_orthogonal v).mpr
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (0 : Coeff 0),map_zero,inner_zero_left]
  | succ n ih =>
    have he := ((tower hu n).val.B.range.mem_orthogonal v).mp
      (ih (fun i hi => h i (by omega)))
    apply ((tower hu (n+1)).val.B.range.mem_orthogonal v).mpr
    rw [next]
    rintro _ ⟨x,rfl⟩
    change ⟪(tower hu n).val.B (Initial.head n x) + Initial.tail n x • vector hu n,v⟫_ℂ = 0
    rw [inner_add_left,he _ (LinearMap.mem_range_self _ _),zero_add]
    change ⟪Initial.tail n x • wave hu n,v.val⟫_ℂ = 0
    rw [inner_smul_left,h n (by omega),mul_zero]

theorem lower (v : Domain U) (h : ∀ i < n, ⟪wave hu i,v.val⟫_ℂ = 0) :
    eigen U n * ‖v‖^2 ≤ ‖G U v‖^2 :=
  (tower hu n).property v (complement hu v h)

end FlatContainers.Plane.Dirichlet.Expansion
#print axioms FlatContainers.Plane.Dirichlet.Expansion.orthonormal
#print axioms FlatContainers.Plane.Dirichlet.Expansion.lower
end


/-!
The selected orthonormal sequence resolves every graph vector in
the wave norm. Its derivative coordinates require only Bessel's
inequality, so no additional density of the form domain in a
separate ambient space is assumed.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Expansion
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace ComplexConjugate

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {n i j : ℕ}

variable (hu : Body U)

def proj (v : Domain U) (s : Finset ℕ) :=
  ∑ j ∈ s, ⟪wave hu j,v.val⟫_ℂ • vector hu j

def rest (v : Domain U) (s : Finset ℕ) := v - proj hu v s

lemma proj_val (v : Domain U) (s : Finset ℕ) :
    (proj hu v s).val = ∑ j ∈ s, ⟪wave hu j,v.val⟫_ℂ • wave hu j := by
  rw [proj,Submodule.coe_sum]
  rfl

lemma rest_orth (v : Domain U) {s : Finset ℕ} (hj : j ∈ s) :
    ⟪wave hu j,(rest hu v s).val⟫_ℂ = 0 := by
  change ⟪wave hu j,v.val - (proj hu v s).val⟫_ℂ = 0
  rw [inner_sub_right,proj_val,inner_sum]
  simp [inner_smul_right,orthonormal_iff_ite.mp (orthonormal hu),hj]

lemma grad_orth (v : Domain U) (s : Finset ℕ) :
    ⟪G U (proj hu v s),G U (rest hu v s)⟫_ℂ = 0 := by
  rw [proj,map_sum,sum_inner]
  apply Finset.sum_eq_zero
  intro j hj
  rw [map_smul,inner_smul_left,modes hu j]
  have he : ⟪(vector hu j).val,(rest hu v s).val⟫_ℂ = 0 := rest_orth hu v hj
  rw [he,mul_zero,mul_zero]

lemma rest_bound (v : Domain U) (s : Finset ℕ) :
    ‖G U (rest hu v s)‖^2 ≤ ‖G U v‖^2 := by
  have he : G U (proj hu v s) + G U (rest hu v s) = G U v := by
    rw [rest,map_sub,add_sub_cancel]
  have hh := norm_add_sq (𝕜 := ℂ) (G U (proj hu v s)) (G U (rest hu v s))
  rw [he,grad_orth] at hh
  rw [hh]
  simp only [map_zero,mul_zero,add_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma spectral_tail (v : Domain U) {s : Finset ℕ} (hs : Finset.range n ⊆ s) :
    eigen U n * ‖rest hu v s‖^2 ≤ ‖G U v‖^2 :=
  (lower hu _ (fun _ hj => rest_orth hu v (hs (Finset.mem_range.mpr hj)))).trans
    (rest_bound hu v s)

theorem resolve (v : Domain U) :
    HasSum (fun j => ⟪wave hu j,v.val⟫_ℂ • wave hu j) v.val := by
  rw [HasSum,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := finite_below compactness U hu (‖G U v‖^2 / ε^2)
  have ht := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn
  have hp : 0 < eigen U (n+1) := (div_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hn
  filter_upwards [eventually_ge_atTop (Finset.range (n+1))] with s hs
  rw [dist_comm,dist_eq_norm,← proj_val]
  change ‖rest hu v s‖ < ε
  have hh := (spectral_tail hu v hs).trans_lt ht
  have hl := lt_of_mul_lt_mul_left hh hp.le
  nlinarith [norm_nonneg (rest hu v s)]

end FlatContainers.Plane.Dirichlet.Expansion
#print axioms FlatContainers.Plane.Dirichlet.Expansion.resolve
end
