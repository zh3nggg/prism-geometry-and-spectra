import Gpt.FlatDomainMultiEntry

/-!
Square modes at squared radius 2j, with the single exception j=2.
The two partial outer rows have the same length and the corner
belongs to the next perfect square.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

namespace Lattice
open Finset

abbrev PairN := ℕ × ℕ
def score (p : PairN) := p.1^2+p.2^2
def wide (p : PairN) := p.1^2+4*p.2^2

def Supply (g : PairN → ℕ) (j N : ℕ) :=
  ∃ A : Finset PairN, j ≤ A.card ∧ ∀ p ∈ A, Box.positive p ∧ g p ≤ N

def block (m : ℕ) := Finset.Icc 1 m ×ˢ Finset.Icc 1 m
def row (m r : ℕ) := ({m+1} : Finset ℕ) ×ˢ Finset.Icc 1 r
def col (m r : ℕ) := Finset.Icc 1 r ×ˢ ({m+1} : Finset ℕ)
def grid (m r : ℕ) := block m ∪ row m r ∪ col m r

lemma count (m r : ℕ) (hr : r ≤ m) : (grid m r).card = m^2+2*r := by
  have h1 : Disjoint (block m) (row m r) := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hx hy
    simp [block,row] at hx hy
    omega
  have h2 : Disjoint (block m ∪ row m r) (col m r) := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hx hy
    simp [block,row,col] at hx hy
    omega
  rw [grid,card_union_of_disjoint h2,card_union_of_disjoint h1]
  simp [block,row,col,pow_two,two_mul,add_assoc]

lemma radius {m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ m) (hr' : 1 ≤ r)
    (hj : m^2+2*r ≤ j+1) : (m+1)^2+r^2 ≤ 2*j := by
  by_cases hh : r = 1
  · subst r
    nlinarith [Nat.mul_le_mul_right m hm]
  have hl : 2 ≤ r := by omega
  zify at hm hr hl hj ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0:ℤ) ≤ m+r-2 by omega)]

lemma large (hj : 4 ≤ j) : Supply score j (2*j) := by
  let m := Nat.sqrt j
  have hm : 2 ≤ m := Nat.le_sqrt'.mpr hj
  have hs : m^2 ≤ j := Nat.sqrt_le' _
  have ht : j < (m+1)^2 := Nat.lt_succ_sqrt' _
  have hu : j ≤ m^2+2*m := by nlinarith
  let r := (j-m^2+1)/2
  have hr : r ≤ m := by unfold r; omega
  have hr' : m^2+2*r ≤ j+1 := by unfold r; omega
  have hb (x : ℕ) (hx : 1 ≤ x) (hx' : x ≤ r) : (m+1)^2+x^2 ≤ 2*j :=
    (Nat.add_le_add_left (Nat.pow_le_pow_left hx' _) _).trans (radius hm hr (hx.trans hx') hr')
  refine ⟨grid m r,by rw [count m r hr]; unfold r; omega,?_⟩
  rintro ⟨x,y⟩ h
  simp only [grid,block,row,col,Finset.mem_union,Finset.mem_product,
    Finset.mem_singleton,Finset.mem_Icc] at h
  rcases h with ((⟨⟨h1,h2⟩,⟨h3,h4⟩⟩|⟨rfl,h3,h4⟩)|⟨⟨h1,h2⟩,rfl⟩)
  · refine ⟨⟨h1,h3⟩,?_⟩
    exact (Nat.add_le_add (Nat.pow_le_pow_left h2 2) (Nat.pow_le_pow_left h4 2)).trans
      (by omega)
  · exact ⟨⟨Nat.succ_pos _,h3⟩,hb y h3 h4⟩
  · exact ⟨⟨h1,Nat.succ_pos _⟩,by simpa only [score,add_comm] using hb x h1 h2⟩

lemma three : Supply score 3 5 := by
  refine ⟨{(1,1),(2,1),(1,2)},by decide,?_⟩
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> norm_num [score,Box.positive]

theorem square (hj : 1 ≤ j) (hn : j ≠ 2) : Supply score j (2*j) := by
  by_cases h : 4 ≤ j
  · exact large h
  have he : j = 1 ∨ j = 3 := by omega
  rcases he with rfl|rfl
  · refine ⟨{(1,1)},by decide,?_⟩
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst p
    norm_num [score,Box.positive]
  · obtain ⟨A,hA,hp⟩ := three
    exact ⟨A,hA,fun p h => ⟨(hp p h).1,(hp p h).2.trans (by decide)⟩⟩

end Lattice
end FlatContainers.Plane.Dirichlet.TwoShapes
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Lattice.square
end


/-!
For the 2:1 rectangle use the first three horizontal harmonics,
then double the first coordinates of square modes with both
allowed parities.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

namespace Lattice
open Finset
variable {N : ℕ}

def even (p : PairN) : PairN := (2*p.1,p.2)
def odd (p : PairN) : PairN := (2*p.1-1,p.2)

lemma copy (h : Supply score j N) : Supply wide (2*j) (4*N) := by
  obtain ⟨A,hA,hp⟩ := h
  have he : Set.InjOn even A := by
    rintro ⟨x,y⟩ _ ⟨z,w⟩ _ h
    simp [even] at h
    exact Prod.ext h.1 h.2
  have ho : Set.InjOn odd A := by
    rintro ⟨x,y⟩ hx ⟨z,w⟩ hz h
    have hl : 1 ≤ x := (hp _ hx).1.1
    have hr : 1 ≤ z := (hp _ hz).1.1
    simp [odd] at h
    exact Prod.ext (show x = z by omega) h.2
  have hd : Disjoint (A.image even) (A.image odd) := by
    refine Finset.disjoint_left.mpr ?_
    intro p he ho
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp ho
    have hl := (hp _ hy).1.1
    have hh : 2*y.1-1 = 2*x.1 := congrArg Prod.fst hy'
    omega
  refine ⟨A.image even ∪ A.image odd,?_,?_⟩
  · rw [card_union_of_disjoint hd,card_image_of_injOn he,card_image_of_injOn ho]
    omega
  intro p h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨h1,h2⟩,h3⟩ := hp x hx
    refine ⟨⟨show 1 ≤ 2*x.1 by omega,h2⟩,?_⟩
    change (2*x.1)^2+4*x.2^2 ≤ 4*N
    unfold score at h3
    nlinarith
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨h1,h2⟩,h3⟩ := hp x hx
    refine ⟨⟨show 1 ≤ 2*x.1-1 by omega,h2⟩,?_⟩
    change (2*x.1-1)^2+4*x.2^2 ≤ 4*N
    unfold score at h3
    nlinarith [Nat.pow_le_pow_left (Nat.sub_le (2*x.1) 1) 2]

lemma horizontal (j : ℕ) : Supply wide j (j^2+4) := by
  refine ⟨Finset.Icc 1 j ×ˢ ({1} : Finset ℕ),by simp,?_⟩
  rintro ⟨x,y⟩ h
  simp only [Finset.mem_product,Finset.mem_Icc,Finset.mem_singleton] at h
  obtain ⟨⟨h1,h2⟩,rfl⟩ := h
  exact ⟨⟨h1,le_rfl⟩,by simpa [wide] using Nat.pow_le_pow_left h2 2⟩

theorem rectangle (hj : 3 ≤ j) : Supply wide j (4*j+4) := by
  by_cases he : j = 3
  · subst j
    obtain ⟨A,hA,hp⟩ := horizontal 3
    exact ⟨A,hA,fun p h => ⟨(hp p h).1,(hp p h).2.trans (by decide)⟩⟩
  by_cases he' : j = 4
  · subst j
    obtain ⟨A,hA,hp⟩ := copy three
    exact ⟨A,by omega,hp⟩
  let m := (j+1)/2
  obtain ⟨A,hA,hp⟩ := copy (square (show 1 ≤ m by unfold m; omega) (by unfold m; omega))
  exact ⟨A,by unfold m at *; omega,fun p h =>
    ⟨(hp p h).1,(hp p h).2.trans (by unfold m; omega)⟩⟩

end Lattice
end FlatContainers.Plane.Dirichlet.TwoShapes
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Lattice.rectangle
end
