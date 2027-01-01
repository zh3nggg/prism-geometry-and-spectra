import Gpt.FlatDomainSpectrum

/-!
Sorting the contributions without any generic simplicity assumption.
The left strip contains a ground state. Its assigned rank must meet
all deficits in the right counting function, including at ties.
-/
noncomputable section
namespace FlatContainers.Plane
open Set
open scoped Pointwise

variable {U V X Y : Region} {n r s : ℕ}

lemma rank_selection {u v : ℕ → ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u 1)
    (hu' : MonotoneOn u (Icc 1 n)) (hv' : MonotoneOn v (Icc 1 n))
    (h : ∀ i, 1 ≤ i → i ≤ n → i ≤ u i + v i) :
    ∃ r s, 1 ≤ r ∧ r+s=n ∧
      ∀ i, 1 ≤ i → i ≤ n → i ≤ min r (u i) + min s (v i) := by
  let A := Finset.Icc 1 n
  let d (i : ℕ) := i-v i
  have ha : A.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image A d ha
  have hj' := Finset.mem_Icc.mp hj
  let r := max 1 (j-v j)
  have hr : r ≤ n := max_le hn ((Nat.sub_le _ _).trans hj'.2)
  have hr' : 1 ≤ r := le_max_left _ _
  refine ⟨r,n-r,hr',by omega,?_⟩
  intro i hi hin
  have hu₀ := hu.trans (hu' ⟨le_rfl,hn⟩ ⟨hi,hin⟩ hi)
  have hv := hmax i (Finset.mem_Icc.mpr ⟨hi,hin⟩)
  have hhi := h i hi hin
  have hhj := h j hj'.1 hj'.2
  have hl : r + i ≤ n + u i := by
    unfold r
    rcases le_total j i with hji|hij
    · have h₁ := hu' hj' ⟨hi,hin⟩ hji
      omega
    · have h₂ := hv' ⟨hi,hin⟩ hj' hij
      omega
  unfold d at hv
  have hri : i ≤ r + v i := by unfold r; omega
  omega

namespace Spectrum
variable (S : Spectrum)

structure Ranks (Y U V : Region) (n r s : ℕ) : Prop where
  left : 1 ≤ r
  total : r+s = n
  cover : ∀ i, 1 ≤ i → i ≤ n →
    i ≤ min r (S.count U (S.value Y i)) + min s (S.count V (S.value Y i))

lemma ranks (hy : Body Y) (hu : Body U) (hv : Regular V)
    (hd : Disjoint U V) (he : Y = U ∪ V) (h₁ : S.value U 1 ≤ S.value Y 1)
    (hn : 1 ≤ n) : ∃ r s, S.Ranks Y U V n r s := by
  obtain ⟨r,s,hr,hrs,h⟩ := rank_selection (u := fun i => S.count U (S.value Y i))
    (v := fun i => S.count V (S.value Y i)) hn ((S.counts hu le_rfl).mpr h₁)
    (fun _ hi _ _ hij => S.count_mono hu.toRegular (S.mono hy hi.1 hij))
    (fun _ hi _ _ hij => S.count_mono hv (S.mono hy hi.1 hij))
    (fun _ hi _ => S.direct hu.toRegular hv hd he hy hi)
  exact ⟨r,s,hr,hrs,h⟩

namespace Ranks
variable {S : Spectrum} (h : S.Ranks Y U V n r s)

include h

lemma final_counts : r ≤ S.count U (S.value Y n) ∧ s ≤ S.count V (S.value Y n) := by
  have hr := h.left
  have he := h.total
  have hh := h.cover n (by omega) le_rfl
  omega

lemma left_value (hu : Body U) : S.value U r ≤ S.value Y n :=
  (S.counts hu h.left).mp h.final_counts.1

lemma right_body (hv : Regular V) (hs : 1 ≤ s) : Body V :=
  S.body_of_count hv (hs.trans h.final_counts.2)

lemma right_value (hv : Body V) (hs : 1 ≤ s) : S.value V s ≤ S.value Y n :=
  (S.counts hv hs).mp h.final_counts.2

lemma only_left (hu : Body U) (hs : s = 0) : S.LE n U Y := by
  intro i hi hin
  apply (S.counts hu hi).mp
  have hh := h.cover i hi hin
  omega

end Ranks

lemma contribution {a t : ℝ} (ha : 0 < a) (hu : Body U) (hx : Body X)
    (h : ∀ i, 1 ≤ i → i ≤ r → S.value X i ≤ a*S.value U i) :
    min r (S.count U t) ≤ S.count X (a*t) := by
  let i := min r (S.count U t)
  rcases Nat.eq_zero_or_pos i with hz|hz
  · exact hz.le.trans (Nat.zero_le _)
  have hh := (S.counts hu hz).mp (min_le_right _ _)
  exact (S.counts hx hz).mpr ((h i hz (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_left hh ha.le))

theorem replace_parts {a : ℝ} {W : Region} (ha : 0 < a) (hs : S.Ranks Y U V n r s)
    (hu : Body U) (hv : Body V) (hx : Body X) (hw : Body W) (hd : Disjoint X W)
    (h₁ : ∀ i, 1 ≤ i → i ≤ r → S.value X i ≤ a*S.value U i)
    (h₂ : ∀ i, 1 ≤ i → i ≤ s → S.value W i ≤ a*S.value V i) :
    ∀ i, 1 ≤ i → i ≤ n → S.value (X ∪ W) i ≤ a*S.value Y i := by
  intro i hi hin
  apply (S.counts (hx.union hw) hi).mp
  rw [S.add hx.toRegular hw.toRegular hd]
  exact (hs.cover i hi hin).trans
    (Nat.add_le_add (S.contribution ha hu hx h₁) (S.contribution ha hv hw h₂))

end Spectrum
end FlatContainers.Plane
