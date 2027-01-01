import Gpt.FlatDomainSobSum
import Mathlib.Order.Lattice.Nat

/-!
For any family of disjoint open sets with finite-area union, the
counts of all finite subfamilies are bounded by the total count.
Consequently only finitely many summands are active at each threshold.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.FiniteBelow
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {ι : Type*} {U : Region} {L : ι → Region} {s t : ℝ} (d : FiniteBelow)

def group (L : ι → Region) (A : Finset ι) := ⋃ i ∈ A, L i

lemma group_subset (L : ι → Region) (A : Finset ι) : group L A ⊆ ⋃ i, L i := by
  exact iUnion₂_subset fun i _ => subset_iUnion L i

lemma group_regular (hu : Regular (⋃ i, L i)) (ho : ∀ i, IsOpen (L i))
    (A : Finset ι) : Regular (group L A) :=
  hu.subset (group_subset _ _) (isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i)

lemma level_mono (hu : Regular U) (hst : s ≤ t) : d.count U s ≤ d.count U t := by
  rcases Nat.eq_zero_or_pos (d.count U s) with hz|hz
  · rw [hz]; exact Nat.zero_le _
  have hb := d.body hu hz
  exact (d.counts hb hz).mpr (((d.counts hb hz).mp le_rfl).trans hst)

variable (h : Spans) (hu : Regular (⋃ i, L i)) (ho : ∀ i, IsOpen (L i))
    (hd : Pairwise (fun i j => Disjoint (L i) (L j)))
include h hu ho hd

theorem finite_sum (A : Finset ι) (t : ℝ) :
    d.count (group L A) t = ∑ i ∈ A, d.count (L i) t := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [group,d.empty]
  | @insert i A hi ih =>
    have he : group L (insert i A) = L i ∪ group L A := by simp [group]
    have hr := hu.subset (subset_iUnion L i) (ho i)
    have hl : Disjoint (L i) (group L A) := by
      exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        hd (show i ≠ j from fun he => hi (he.symm ▸ hj))
    rw [he,d.add h hr (group_regular hu ho A) hl,ih,Finset.sum_insert hi]

theorem active (t : ℝ) :
    ∃ A : Finset ι, ∀ i ∉ A, d.count (L i) t = 0 := by
  classical
  let n (A : Finset ι) := ∑ i ∈ A, d.count (L i) t
  have hb : BddAbove (range n) := by
    refine ⟨d.count (⋃ i, L i) t,?_⟩
    rintro _ ⟨A,rfl⟩
    rw [show n A = d.count (group L A) t from (d.finite_sum h hu ho hd A t).symm]
    exact d.set_mono (group_regular hu ho A) hu (group_subset L A) t
  obtain ⟨A,hA⟩ := Nat.sSup_mem (range_nonempty n) hb
  refine ⟨A,?_⟩
  intro i hi
  have hh : n (insert i A) ≤ n A :=
    (le_csSup hb (mem_range_self (insert i A))).trans hA.symm.le
  unfold n at hh
  rw [Finset.sum_insert hi] at hh
  omega

end FlatContainers.Plane.Dirichlet.FiniteBelow
