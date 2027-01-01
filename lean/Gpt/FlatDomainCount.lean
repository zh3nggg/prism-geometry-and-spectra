import Gpt.FlatDomainComponents

/-!
Even when the terminal eigenvalue has high multiplicity, at most n
components can occur. Among any n+1 components discard one whose ground
state has maximal energy. The other n suffice above that threshold.
-/
noncomputable section
namespace FlatContainers.Plane.Spectrum
open Real MeasureTheory Set
open scoped ENNReal Pointwise

variable {U V X : Region} {n : ℕ} {S : Spectrum}

lemma Minimal.finite_bound (h : S.Minimal n U) (hu : Body U) (hn : 1 ≤ n)
    (F : Finset Region) (hf : ∀ X ∈ F, X ∈ components U) : F.card ≤ n := by
  classical
  by_contra! hsize
  obtain ⟨X,hx,hmax⟩ := Finset.exists_max_image F (fun X => S.value X 1)
    (Finset.card_pos.mp (by omega))
  have hc := hf X hx
  have hb := Component.body hu.toRegular hc
  let V := U \ X
  have hv : Regular V := Component.rest hu.toRegular hc
  obtain ⟨hd,he⟩ := Component.split (Component.subset hc)
  let A := F.erase X
  have hA (Y : Region) (hy : Y ∈ A) := hf Y (Finset.mem_of_mem_erase hy)
  have hs (Y : Region) (hy : Y ∈ A) : Y ⊆ V := by
    intro z hz
    have hh := Component.disjoint (hA Y hy) hc (Finset.mem_erase.mp hy).1
    exact ⟨Component.subset (hA Y hy) hz,disjoint_left.mp hh hz⟩
  have hl (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : i ≤ S.count V (S.value U i) := by
    rcases lt_or_ge (S.value U i) (S.value X 1) with hi'|hi'
    · have hzero : S.count X (S.value U i) = 0 := by
        by_contra! hn'
        exact hi'.not_ge ((S.counts hb le_rfl).mp (Nat.one_le_iff_ne_zero.mpr hn'))
      have hh := S.direct hb.toRegular hv hd he hu hi
      rwa [hzero,zero_add] at hh
    · have hleft := (Component.sums S hu.toRegular A hA hv sdiff_subset hs (S.value U i)).1
      have hh : (∑ _ ∈ A, (1:ℕ)) ≤ ∑ Y ∈ A, S.count Y (S.value U i) := by
        apply Finset.sum_le_sum
        intro Y hy
        exact (S.counts (Component.body hu.toRegular (hA Y hy)) le_rfl).mpr
          ((hmax Y (Finset.mem_of_mem_erase hy)).trans hi')
      refine le_trans ?_ (hh.trans hleft)
      simp only [Finset.sum_const,smul_eq_mul,mul_one,A,Finset.card_erase_of_mem hx]
      omega
  have hv' := S.body_of_count hv (hl 1 le_rfl hn)
  have ha := h.area_le hu hv' (fun i hi hin => (S.counts hv' hi).mp (hl i hi hin))
  have hu' : area U = area X + area V := (congrArg area he).trans (area_add hb.toRegular hv hd)
  linarith only [ha,hu',hb.pos]

theorem Minimal.components_finite (h : S.Minimal n U) (hu : Body U) (hn : 1 ≤ n) :
    (components U).Finite := by
  by_contra! hi
  obtain ⟨F,hF,hcard⟩ := hi.exists_subset_card_eq (n+1)
  have hh := h.finite_bound hu hn F (fun _ hx => hF hx)
  omega

end FlatContainers.Plane.Spectrum
