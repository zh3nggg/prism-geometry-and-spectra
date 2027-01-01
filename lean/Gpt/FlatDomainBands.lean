import Gpt.FlatDomainSpectrum

/-!
A missing periodic line splits an arbitrary open set, including one
with infinitely many connected components, into an integer family of
strips. One strip supplies the first eigenvalue.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set
open scoped ENNReal Pointwise

variable {U V Y : Region} {P l : ℝ} {a : Bool}

def Gap (Y : Region) (a : Bool) (P : ℝ) :=
  ∃ l : ℝ, ∀ x ∈ Y, ∀ j : ℤ, coord a x ≠ l + (j:ℝ)*P

def band (Y : Region) (a : Bool) (P l : ℝ) (i : ℤ) :=
  Y ∩ {x | coord a x ∈ Ioo (l+(i:ℝ)*P) (l+(i:ℝ)*P+P)}

lemma band_open (hy : IsOpen Y) (a : Bool) (P l : ℝ) (i : ℤ) :
    IsOpen (band Y a P l i) := by
  have hc : Continuous (coord a) := by
    cases a
    · exact continuous_fst
    · exact continuous_snd
  exact hy.inter (isOpen_Ioo.preimage hc)

lemma band_lt {i j : ℤ} (hP : 0 < P) (hij : i < j) :
    Disjoint (band Y a P l i) (band Y a P l j) := by
  have h : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
  apply disjoint_left.mpr
  intro x hi hj
  linarith only [hi.2.2,hj.2.1,mul_le_mul_of_nonneg_right h hP.le]

lemma bands (hg : Gap Y a P) (hP : 0 < P) :
    ∃ l : ℝ, Y = ⋃ i, band Y a P l i := by
  obtain ⟨l,hl⟩ := hg
  refine ⟨l,Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)⟩
  intro x hx
  let i := ⌊(coord a x - l)/P⌋
  have hi : (i:ℝ) ≤ (coord a x - l)/P := Int.floor_le _
  have hj : (coord a x - l)/P < (i:ℝ)+1 := Int.lt_floor_add_one _
  have h₀ := (le_div_iff₀ hP).mp hi
  have h₁ := (div_lt_iff₀ hP).mp hj
  exact mem_iUnion.mpr ⟨i,hx,lt_of_le_of_ne (by linarith only [h₀]) (hl x hx i).symm,
    by linarith only [h₁]⟩

namespace Spectrum
variable (S : Spectrum)

theorem ground_band (hy : Body Y) (hg : Gap Y a P) (hP : 0 < P) :
    ∃ U V : Region, Body U ∧ Regular V ∧ Disjoint U V ∧ Y = U ∪ V ∧
      Thin U a P ∧ S.value U 1 ≤ S.value Y 1 := by
  obtain ⟨l,he⟩ := bands hg hP
  let L := band Y a P l
  have he' : Y = ⋃ i, L i := he
  have hd : Pairwise (fun i j => Disjoint (L i) (L j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact band_lt hP h
    · exact (band_lt hP h).symm
  have ho : ∀ i, IsOpen (L i) := band_open hy.opens a P l
  have hu : Regular (⋃ i, L i) := he' ▸ hy.toRegular
  have hs : S.count Y (S.value Y 1) = ∑' i, S.count (L i) (S.value Y 1) := by
    exact (congrArg (fun Z => S.count Z (S.value Y 1)) he').trans (S.sum L hu ho hd _)
  have hc := (S.counts (j := 1) (t := S.value Y 1) hy le_rfl).mpr le_rfl
  have hm : ∃ i, 1 ≤ S.count (L i) (S.value Y 1) := by
    by_contra! h
    have hz (i : ℤ) : S.count (L i) (S.value Y 1) = 0 := by specialize h i; omega
    simp only [hz,tsum_zero] at hs
    omega
  obtain ⟨i,hi⟩ := hm
  let V := ⋃ j, ⋃ (_ : j ≠ i), L j
  have hv : V ⊆ Y := iUnion_subset fun _ => iUnion_subset fun _ => inter_subset_left
  have hv' : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
  have hh : Body (L i) := S.body_of_count (hy.toRegular.subset inter_subset_left (ho i)) hi
  refine ⟨L i,V,hh,hy.toRegular.subset hv hv',?_,?_,?_,(S.counts hh le_rfl).mp hi⟩
  · apply disjoint_left.mpr
    intro x hxi hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
    exact disjoint_left.mp (hd hj.symm) hxi hxj
  · refine Subset.antisymm ?_ (union_subset inter_subset_left hv)
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ i, L i from he' ▸ hx)
    rcases eq_or_ne j i with rfl|hne
    · exact Or.inl hj
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,hne,hj⟩)
  · exact ⟨l+(i:ℝ)*P,fun _ h => h.2⟩

end Spectrum
end FlatContainers.Plane
