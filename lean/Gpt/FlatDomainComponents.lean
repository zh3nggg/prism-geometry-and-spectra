import Gpt.FlatDomainMinimal
import Mathlib.Topology.Connected.LocallyConnected

/-!
Topology of connected components and finite additivity on subfamilies.
We do not require a finite number of connected components a priori.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set
open scoped ENNReal Pointwise Topology

variable {U V X Y Z : Region} {x : Point} {S : Spectrum}

def components (U : Region) : Set Region :=
  {X | ∃ x ∈ U, connectedComponentIn U x = X}

namespace Component

lemma subset (hx : X ∈ components U) : X ⊆ U := by
  obtain ⟨x,_,rfl⟩ := hx
  exact connectedComponentIn_subset _ _

lemma eq (hx : X ∈ components U) (h : x ∈ X) :
    X = connectedComponentIn U x := by
  obtain ⟨y,_,rfl⟩ := hx
  exact connectedComponentIn_eq h

lemma disjoint (hx : X ∈ components U) (hy : Y ∈ components U)
    (hne : X ≠ Y) : Disjoint X Y := by
  exact disjoint_left.mpr fun _ h h' => hne ((eq hx h).trans (eq hy h').symm)

lemma body (h : Regular U) (hx : X ∈ components U) : Body X := by
  obtain ⟨x,hx,rfl⟩ := hx
  exact ⟨h.subset (connectedComponentIn_subset _ _) h.opens.connectedComponentIn,
    ⟨x,mem_connectedComponentIn hx⟩⟩

lemma connected (hx : X ∈ components U) : IsPreconnected X := by
  obtain ⟨x,_,rfl⟩ := hx
  exact isPreconnected_connectedComponentIn

lemma rest (h : Regular U) (hx : X ∈ components U) : Regular (U \ X) := by
  refine h.subset sdiff_subset (isOpen_iff_mem_nhds.mpr ?_)
  intro x hs
  have hh : connectedComponentIn U x ∈ components U := ⟨x,hs.1,rfl⟩
  have hne : connectedComponentIn U x ≠ X :=
    fun he => hs.2 (he ▸ mem_connectedComponentIn hs.1)
  have hc := (body h hh).opens.mem_nhds (mem_connectedComponentIn hs.1)
  exact Filter.mem_of_superset hc (fun _ hz =>
    ⟨subset hh hz,fun hz' => disjoint_left.mp (disjoint hh hx hne) hz hz'⟩)

lemma split (hx : X ⊆ U) : Disjoint X (U \ X) ∧ U = X ∪ (U \ X) := by
  refine ⟨disjoint_left.mpr fun _ h h' => h'.2 h,?_⟩
  exact Subset.antisymm (fun x h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩)
    (union_subset hx sdiff_subset)

lemma sums (S : Spectrum) (h : Regular U) (F : Finset Region)
    (hf : ∀ X ∈ F, X ∈ components U) (hv : Regular V) (hs : V ⊆ U)
    (hsub : ∀ X ∈ F, X ⊆ V) (t : ℝ) :
    (∑ X ∈ F, S.count X t) ≤ S.count V t ∧ (∑ X ∈ F, area X) ≤ area V := by
  classical
  induction F using Finset.induction_on generalizing V with
  | empty => simp only [Finset.sum_empty]; exact ⟨Nat.zero_le _,measureReal_nonneg⟩
  | @insert X F hn ih =>
    have hX := hf X (Finset.mem_insert_self _ _)
    have hX' := hsub X (Finset.mem_insert_self _ _)
    have hrest := rest h hX
    have hV : Regular (V \ X) := by
      have he : V \ X = V ∩ (U \ X) :=
        Subset.antisymm (fun _ hz => ⟨hz.1,hs hz.1,hz.2⟩) (fun _ hz => ⟨hz.1,hz.2.2⟩)
      rw [he]
      exact hv.subset inter_subset_left (hv.opens.inter hrest.opens)
    have hh := ih (fun Y hY => hf Y (Finset.mem_insert_of_mem hY)) hV (sdiff_subset.trans hs)
      (fun Y hY z hz => ⟨hsub Y (Finset.mem_insert_of_mem hY) hz,
        fun hz' => disjoint_left.mp (disjoint (hf Y (Finset.mem_insert_of_mem hY)) hX
          (by rintro rfl; exact hn hY)) hz hz'⟩)
    obtain ⟨hd,he⟩ := split hX'
    have hreg := (body h hX).toRegular
    rw [Finset.sum_insert hn,Finset.sum_insert hn]
    exact ⟨(Nat.add_le_add_left hh.1 _).trans ((S.add hreg hV hd t).symm.le.trans
      (congrArg (fun Z => S.count Z t) he.symm).le),
      (add_le_add_right hh.2 _).trans ((area_add hreg hV hd).symm.le.trans
        (congrArg area he.symm).le)⟩

end Component
end FlatContainers.Plane
