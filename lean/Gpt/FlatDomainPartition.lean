import Gpt.FlatDomainLayers

/-!
The coordinate on a planar family is s = ∫ dx/L. On [0,B] divide it
into N successive arcs and let δ be distance to their endpoints. Its
distribution under ds has at most two contributions of length t per arc.
-/
noncomputable section
namespace FlatContainers.Sections
open Real Set MeasureTheory Filter
open scoped ENNReal

structure Partition (B : ℝ) (N : ℕ) where
  edge : ℕ → ℝ
  start : edge 0 = 0
  stop : edge N = B
  order : ∀ {i j : ℕ}, i < j → j ≤ N → edge i < edge j

namespace Partition
variable {B t : ℝ} {N : ℕ} (p : Partition B N)

def arc (i : ℕ) := Ioc (p.edge i) (p.edge (i+1))

def cone (i : ℕ) (s : ℝ) := max (min (s-p.edge i) (p.edge (i+1)-s)) 0

def δ (s : ℝ) := ∑ i ∈ Finset.range N, p.cone i s

lemma mono {i j : ℕ} (hi : i ≤ j) (hj : j ≤ N) : p.edge i ≤ p.edge j :=
  hi.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (p.order h hj).le

lemma bounds {i : ℕ} (hi : i ≤ N) : p.edge i ∈ Icc 0 B :=
  ⟨p.start.symm.le.trans (p.mono (Nat.zero_le _) hi),(p.mono hi le_rfl).trans p.stop.le⟩

lemma cover {s : ℝ} (hs : s ∈ Ioc 0 B) : ∃ i < N, s ∈ p.arc i := by
  have he : ∃ j, s ≤ p.edge j := ⟨N,hs.2.trans p.stop.symm.le⟩
  let j := Nat.find he
  have hj : s ≤ p.edge j := Nat.find_spec he
  have h₀ : j ≠ 0 := by
    intro hz
    rw [hz,p.start] at hj
    exact hs.1.not_ge hj
  have hb : j ≤ N := Nat.find_min' he (hs.2.trans p.stop.symm.le)
  exact ⟨j-1,by omega,lt_of_not_ge (Nat.find_min he (show j-1 < j by omega)),
    by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩

lemma continuous : Continuous p.δ := by
  unfold δ cone
  fun_prop

lemma delta_on {s : ℝ} {i : ℕ} (hi : i < N) (hs : s ∈ p.arc i) :
    p.δ s = min (s-p.edge i) (p.edge (i+1)-s) := by
  unfold δ
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · exact max_eq_left (le_min (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2))
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    apply max_eq_right
    rcases lt_or_gt_of_ne hne with h|h
    · exact (min_le_right _ _).trans
        (sub_nonpos.mpr ((p.mono (show j+1 ≤ i by omega) hi.le).trans hs.1.le))
    · exact (min_le_left _ _).trans
        (sub_nonpos.mpr (hs.2.trans (p.mono (show i+1 ≤ j by omega) hj'.le)))

lemma zero : p.δ 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact max_eq_right ((min_le_left _ _).trans
    (sub_nonpos.mpr (p.bounds (Finset.mem_range.mp hi).le).1))

def ends (i : ℕ) (t : ℝ) :=
  Icc (p.edge i) (p.edge i+t) ∪ Icc (p.edge (i+1)-t) (p.edge (i+1))

lemma distribution (ht : 0 ≤ t) :
    (volume.restrict (Ioc 0 B)).real {s | p.δ s ≤ t} ≤ 2*(N:ℝ)*t := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 B)
  let A (i : ℕ) := p.ends i t
  have hA (i : ℕ) : μ.real (A i) ≤ 2*t := by
    have hc : volume.real (A i) ≤ 2*t := by
      unfold A ends
      refine (measureReal_union_le _ _).trans ?_
      rw [Real.volume_real_Icc,Real.volume_real_Icc]
      simp only [add_sub_cancel_left,sub_sub_cancel,max_eq_left ht]
      linarith
    unfold μ
    rw [measureReal_restrict_apply' measurableSet_Ioc]
    exact (measureReal_mono inter_subset_left (by unfold A ends; finiteness)).trans hc
  let E := ⋃ i ∈ Finset.range N, A i
  have hsub : {s | p.δ s ≤ t} ∩ Ioc 0 B ⊆ E ∩ Ioc 0 B := by
    rintro s ⟨h,hs⟩
    obtain ⟨i,hi,his⟩ := p.cover hs
    change p.δ s ≤ t at h
    rw [p.delta_on hi his] at h
    refine ⟨mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,?_⟩,hs⟩
    rcases min_le_iff.mp h with h|h
    · exact Or.inl ⟨his.1.le,by linarith only [h]⟩
    · exact Or.inr ⟨by linarith only [h],his.2⟩
  have hm : μ.real {s | p.δ s ≤ t} ≤ μ.real E := by
    unfold μ
    rw [measureReal_restrict_apply' measurableSet_Ioc,measureReal_restrict_apply' measurableSet_Ioc]
    exact measureReal_mono hsub (measure_ne_top_of_subset inter_subset_right (by finiteness))
  refine hm.trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => hA i)).trans ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Partition
end FlatContainers.Sections
