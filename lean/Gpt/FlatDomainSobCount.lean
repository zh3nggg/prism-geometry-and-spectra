import Gpt.FlatDomainSobFirst

/-!
The variational levels are ordered even before a discrete resolution
is available. A finite counting function then amounts to the levels
eventually crossing each prescribed finite threshold.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n : ℕ} {a t : ℝ}

def join (j n : ℕ) : Coeff (j+n) ≃ₗ[ℂ] Coeff j × Coeff n :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Coeff,Module.finrank_prod])

lemma smaller (h : j ≤ n) (ha : a ∈ (form U).admissible n) :
    a ∈ (form U).admissible j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨hp,R,hr,he⟩ := ha
  let T := (join j k).symm.toLinearMap.comp (LinearMap.inl ℂ (Coeff j) (Coeff k))
  refine ⟨hp,R.comp T,?_,fun x => he _⟩
  intro x y heq
  have hh : (x,(0:Coeff k)) = (y,0) := (join j k).symm.injective (hr heq)
  exact congrArg Prod.fst hh

lemma ordered (hu : Body U) (h : j ≤ n) : eigen U j ≤ eigen U n := by
  apply le_csInf (show ((form U).admissible n).Nonempty from
    finite_trials volume axes hu.opens hu.inhabited n)
  exact fun _ ha => (form U).minmax (smaller h ha)

lemma nonneg (hu : Body U) (j : ℕ) : 0 ≤ eigen U j :=
  le_csInf (show ((form U).admissible j).Nonempty from
    finite_trials volume axes hu.opens hu.inhabited j) (fun _ ha => ha.1)

def FiniteBelow := ∀ U, Body U → ∀ t : ℝ, ∃ n : ℕ, t < eigen U (n+1)

namespace FiniteBelow
open Classical

def count (d : FiniteBelow) (U : Region) (t : ℝ) :=
  if hu : Body U then Nat.find (d U hu t) else 0

variable (d : FiniteBelow)

lemma empty (t : ℝ) : d.count ∅ t = 0 := by
  have hh : ¬ Body ∅ := fun h => not_nonempty_empty h.inhabited
  exact dite_eq_right hh

lemma next (hu : Body U) (t : ℝ) : t < eigen U (d.count U t+1) := by
  rw [count,dite_eq_left hu]
  exact Nat.find_spec (d U hu t)

lemma counts (hu : Body U) (hj : 1 ≤ j) : j ≤ d.count U t ↔ eigen U j ≤ t := by
  constructor
  · intro h
    rw [count,dite_eq_left hu] at h
    have hh := Nat.find_min (d U hu t) (show j-1 < Nat.find (d U hu t) by omega)
    rw [Nat.sub_add_cancel hj] at hh
    exact le_of_not_gt hh
  · intro h
    by_contra! hlt
    exact (d.next hu t).not_ge ((ordered hu hlt).trans h)

lemma body (h : Regular U) (hn : 0 < d.count U t) : Body U := by
  refine ⟨h,Set.ne_empty_iff_nonempty.mp ?_⟩
  intro he
  rw [he,d.empty] at hn
  omega

lemma set_mono {V : Region} (hu : Regular U) (hv : Regular V) (hs : U ⊆ V) (t : ℝ) :
    d.count U t ≤ d.count V t := by
  rcases Nat.eq_zero_or_pos (d.count U t) with hz|hz
  · rw [hz]; exact Nat.zero_le _
  have hb := d.body hu hz
  have hc : Body V := ⟨hv,hb.inhabited.mono hs⟩
  exact (d.counts hc hz).mpr ((antitone hb hs _).trans ((d.counts hb hz).mp le_rfl))

end FiniteBelow
end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.ordered
#print axioms FlatContainers.Plane.Dirichlet.FiniteBelow.counts
