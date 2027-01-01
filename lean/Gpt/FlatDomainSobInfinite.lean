import Gpt.FlatDomainSobFinite

/-!
Countable spectral addition from compact support. A finite subfamily
already contains every mode up to the enlarged threshold t+1. A small
increase of t within that subfamily therefore leaves its count unchanged
and also rules out contributions from the remaining components.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.FiniteBelow
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {ι : Type*} {L : ι → Region} {s t : ℝ} (d : FiniteBelow)

lemma capture (hb : Body (⋃ i, L i)) (ho : ∀ i, IsOpen (L i))
    (hst : t < s) (ht : 1 ≤ d.count (⋃ i, L i) t) (A : Finset ι) :
    ∃ B : Finset ι, A ⊆ B ∧ d.count (⋃ i, L i) t ≤ d.count (group L B) s := by
  classical
  let j := d.count (⋃ i, L i) t
  have he : eigen (⋃ i, L i) j < s := ((d.counts hb ht).mp le_rfl).trans_lt hst
  obtain ⟨b,⟨K,hK,hsub,hprice⟩,hle⟩ :
      ∃ b ∈ Spectrum.coreCosts (smooth volume axes) (⋃ i, L i) j, b < s := by
    by_contra! h
    exact he.not_ge ((le_csInf (trials hb j) h).trans_eq (core _ _).symm)
  obtain ⟨B,hB⟩ := hK.elim_finite_subcover L ho hsub
  obtain ⟨x,hx⟩ := hb.inhabited
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  let C := insert i (A ∪ B)
  have hc : Body (group L C) :=
    ⟨group_regular hb.toRegular ho C,⟨x,mem_iUnion₂.mpr ⟨i,by simp [C],hi⟩⟩⟩
  have hh : K ⊆ group L C := by
    refine hB.trans ?_
    exact iUnion₂_subset fun l hl => subset_iUnion₂ (s := fun l (_ : l ∈ C) => L l) l
      (show l ∈ C by simp [C,hl])
  refine ⟨C,by intro i hi; simp [C,hi],(d.counts hc ht).mpr ?_⟩
  rw [core]
  exact (csInf_le (prices_bdd volume axes (group L C) j) ⟨K,hK,hh,hprice⟩).trans hle.le

theorem sum (h : Spans) (hu : Regular (⋃ i, L i)) (ho : ∀ i, IsOpen (L i))
    (hd : Pairwise (fun i j => Disjoint (L i) (L j))) (t : ℝ) :
    d.count (⋃ i, L i) t = ∑' i, d.count (L i) t := by
  classical
  have hr (i : ι) := hu.subset (subset_iUnion L i) (ho i)
  rcases Nat.eq_zero_or_pos (d.count (⋃ i, L i) t) with hz|hz
  · have hh (i : ι) : d.count (L i) t = 0 :=
      Nat.eq_zero_of_le_zero ((d.set_mono (hr i) hu (subset_iUnion L i) t).trans hz.le)
    simp [hh,hz]
  have hb := d.body hu hz
  obtain ⟨A,hA⟩ := d.active h hu ho hd (t+1)
  obtain ⟨x,hx⟩ := hb.inhabited
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  let B := insert i A
  have hb' : Body (group L B) :=
    ⟨group_regular hu ho B,⟨x,mem_iUnion₂.mpr ⟨i,by simp [B],hi⟩⟩⟩
  have hzero (r : ℝ) (hr' : r ≤ t+1) (k : ι) (hk : k ∉ B) : d.count (L k) r = 0 :=
    Nat.eq_zero_of_le_zero ((d.level_mono (hr k) hr').trans
      (hA k (fun h => hk (Finset.mem_insert_of_mem h))).le)
  rw [tsum_eq_sum (s := B) (hzero t (by linarith)),← d.finite_sum h hu ho hd]
  refine le_antisymm ?_ (d.set_mono hb'.toRegular hu (group_subset _ B) _)
  obtain ⟨s,hs,hs'⟩ := exists_between
    (lt_min (show t < t+1 by linarith) (d.next hb' t))
  obtain ⟨C,hC,hcount⟩ := d.capture hb ho hs hz B
  have he : d.count (group L B) s = d.count (group L C) s := by
    rw [d.finite_sum h hu ho hd,d.finite_sum h hu ho hd]
    exact Finset.sum_subset hC fun j _ hj => hzero s (lt_min_iff.mp hs').1.le j hj
  rw [← he] at hcount
  by_contra! hh
  have hk := (d.counts hb' (Nat.succ_pos (d.count (group L B) t))).mp
    (le_trans hh hcount)
  exact (lt_min_iff.mp hs').2.not_ge hk

end FlatContainers.Plane.Dirichlet.FiniteBelow
#print axioms FlatContainers.Plane.Dirichlet.FiniteBelow.sum
