import Gpt.FlatDomainPhaseMarks

/-!
Select disjoint intervals from the integer records. Only a factor two in
the number of indices is lost. No rank or phase enters the selection.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset

def spaced (A : Finset ℕ) (r : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → x+r < y

lemma pick (B : Finset ℕ) (r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ B ∧ spaced A r ∧ B.card ≤ A.card*(2*r+1) := by
  classical
  let S := B.powerset.filter (fun A => spaced A r)
  have he : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [spaced]⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image S Finset.card he
  obtain ⟨hB,hs⟩ := mem_filter.mp hA
  have ha := mem_powerset.mp hB
  let W (x : ℕ) := Icc (x-r) (x+r)
  have hcov : B ⊆ A.biUnion W := by
    intro x hx
    by_contra hn
    have hu (z) (hz : z ∈ A) : x < z-r ∨ z+r < x := by
      by_contra! hh
      exact hn (mem_biUnion.mpr ⟨z,hz,mem_Icc.mpr ⟨hh.1,hh.2⟩⟩)
    have ht : spaced (insert x A) r := by
      intro i hi j hj hij
      rcases mem_insert.mp hi with h₁|h₁ <;> rcases mem_insert.mp hj with h₂|h₂
      · omega
      · have := hu j h₂
        omega
      · have := hu i h₁
        omega
      · exact hs i h₁ j h₂ hij
    have hi : insert x A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx ha),ht⟩
    have hx' : x ∉ A := by intro h; have := hu x h; omega
    have hh := hmax _ hi
    rw [card_insert_of_notMem hx'] at hh
    omega
  refine ⟨A,ha,hs,(card_le_card hcov).trans (card_biUnion_le.trans ?_)⟩
  have hb (x : ℕ) (_ : x ∈ A) : (W x).card ≤ 2*r+1 := by
    unfold W; rw [Nat.card_Icc]
    omega
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hb

def run (r x : ℕ) := Icc (x-3*r) (x-2*r)

structure Blocks (L : Ladder) (N : ℕ) (A : Finset ℕ) (r : ℕ) : Prop where
  size : (N:ℝ)/1000 ≤ (A.biUnion (run r)).card
  disjoint : (A : Set ℕ).PairwiseDisjoint (run r)
  located : ∀ x ∈ A, run r x ⊆ Icc N (16*N)
  long : ∀ x ∈ A, √(N:ℝ)/512 ≤ (run r x).card
  individual : ∀ x ∈ A, ∀ j ∈ run r x, 4*((j:ℝ)+√(N:ℝ)/512) < L.z (j-1)
  simultaneous : ∀ x ∈ A, ∀ j ∈ run r x, ∀ y : ℝ, j ≤ y → y ≤ (j:ℝ)+√(N:ℝ)/512 →
    ∀ s : ℝ, 0 ≤ s → L.moment s (4*y) < weyl.moment s (4*y)

theorem blocks {L : Ladder} {N : ℕ} (g : L.Growth) (hg : L.GlobalFirst) (hn : 2^20 ≤ N) :
    ∃ A : Finset ℕ, Blocks L N A ⌈√(N:ℝ)/512⌉₊ := by
  let r := ⌈√(N:ℝ)/512⌉₊
  obtain ⟨B,hB,h⟩ := g.windows hg hn
  obtain ⟨A,hA,hs,hh⟩ := pick B r
  have hb (x : ℕ) (hx : x ∈ A) : N + 3*r ≤ x ∧ x ≤ 16*N :=
    ⟨(h x (hA hx)).1,(h x (hA hx)).2.1⟩
  have hd : (A : Set ℕ).PairwiseDisjoint (run r) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun j hj hj' => ?_
    have h₁ := mem_Icc.mp hj
    have h₂ := mem_Icc.mp hj'
    have h₃ := hb _ hx
    have h₄ := hb _ hy
    rcases lt_or_gt_of_ne hxy with ht|ht
    · have := hs x hx y hy ht
      omega
    · have := hs y hy x hx ht
      omega
  have hw (x : ℕ) (hx : x ∈ A) : (run r x).card = r+1 := by
    have := hb _ hx
    rw [run,Nat.card_Icc]
    omega
  refine ⟨A,?_,hd,?_,?_,?_,?_⟩
  · have hh' : (A.biUnion (run r)).card = A.card*(r+1) := by
      rw [card_biUnion hd,sum_congr rfl hw,sum_const,smul_eq_mul]
    have hn' : B.card ≤ 2*(A.biUnion (run r)).card := by
      rw [hh']
      refine hh.trans ?_
      nlinarith
    have hn'' : (B.card:ℝ) ≤ 2*((A.biUnion (run r)).card:ℝ) := by exact_mod_cast hn'
    change (N:ℝ)/1000 ≤ ((A.biUnion (run r)).card:ℝ)
    linarith
  · intro x hx j hj
    have hi := mem_Icc.mp hj
    have := hb _ hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro x hx
    change √(N:ℝ)/512 ≤ (run r x).card
    rw [hw _ hx]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ r))
  · intro x hx j hj
    exact ((h x (hA hx)).2.2 _ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).1
  · intro x hx j hj
    exact ((h x (hA hx)).2.2 _ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2

end FlatContainers.Phase

