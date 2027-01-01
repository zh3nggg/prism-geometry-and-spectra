import Gpt.FlatDomainRiseCompare

/-!
For sparse prefixes the shifted mean bound controls a whole
straight line of slope two in units of π². For dense prefixes
we use the tangent at z/3. Only nineteen small orders need
a more precise lattice count.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes.Cap
open Real MeasureTheory Set Filter Variational Sob Metric Riesz
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

def slots (n : ℕ) := 21*n/5
def toll (n : ℕ) : ℝ := 12*slots n

def small : ℕ → ℕ
  | 0 => 0
  | 1 => 32
  | 2 => 64
  | 3 => 96
  | 4 => 128
  | 5 => 160
  | 6 => 160
  | 7 => 208
  | 8 => 232
  | 9 => 272
  | 10 => 296
  | 11 => 320
  | 12 => 320
  | 13 => 328
  | 14 => 400
  | 15 => 416
  | 16 => 416
  | 17 => 424
  | 18 => 488
  | 19 => 520
  | _ => 0

def weight (j : ℕ) := if j < 20 then small j else 27*j

def target (j : ℕ) : ℝ := weight j*π^2/16

lemma pi_price : π^2 ≤ 9.87 := by
  linarith only [pow_lt_pow_left₀ pi_lt_d4 pi_pos.le (by decide : (2:ℕ) ≠ 0)]

lemma short (j : ℕ) : weight j ≤ 32*j := by
  by_cases h : j < 20
  · have H : ∀ i : Fin 20, small i.val ≤ 32*i.val := by decide +kernel
    rw [weight,ite_eq_left h]
    exact H ⟨j,h⟩
  rw [weight,ite_eq_right h]
  omega

lemma tiny (hj : j ≤ 4) : weight j = 32*j := by
  have H : ∀ i : Fin 5, weight i.val = 32*i.val := by decide +kernel
  exact H ⟨j,by omega⟩

lemma high_lower (n : ℕ) : 48*n ≤ toll n := by
  have h : 48*n ≤ 12*slots n := by unfold slots; omega
  unfold toll
  exact_mod_cast h

lemma high_late (n : ℕ) : 50*n ≤ toll (n+1) := by
  have h : 50*n ≤ 12*slots (n+1) := by unfold slots; omega
  unfold toll
  exact_mod_cast h

set_option maxHeartbeats 1400000 in
lemma dense_table : ∀ i : Fin 20, ∀ m : Fin 34, i.val ≤ m.val → 9*m.val ≤ 16*i.val →
    6*i.val*987*weight i.val ≤ 1600*(3*i.val-m.val)*12*slots (m.val+1) := by
  decide +kernel

lemma finite_price (hj : j < 20) (hjn : j ≤ n) (hr : 9*n ≤ 16*j) :
    6*j*target j ≤ (3*(j:ℝ)-n)*toll (n+1) := by
  have ht := dense_table ⟨j,hj⟩ ⟨n,by omega⟩ hjn hr
  have h : 6*(j:ℝ)*987*weight j ≤
      1600*((3*j-n:ℕ):ℝ)*12*slots (n+1) := by exact_mod_cast ht
  rw [Nat.cast_sub (show n ≤ 3*j by omega)] at h
  push_cast at h
  unfold target toll
  linarith only [h,mul_le_mul_of_nonneg_left pi_price
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) (weight j)))]

lemma dense_price (hj : 20 ≤ j) (hjn : j ≤ n) (hr : 9*n ≤ 16*j) :
    6*j*target j ≤ (3*(j:ℝ)-n)*toll (n+1) := by
  have h₁ : 0 ≤ (n:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hjn)
  have h₂ : 0 ≤ 2*(j:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast (show n ≤ 2*j by omega))
  have h₃ : 0 ≤ 3*(j:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast (show n ≤ 3*j by omega))
  rw [target,weight,ite_eq_right (not_lt.mpr hj)]
  push_cast
  linarith only [mul_nonneg h₁ h₂,mul_le_mul_of_nonneg_left (high_late n) h₃,
    mul_le_mul_of_nonneg_left pi_price (sq_nonneg (j:ℝ)),sq_nonneg (j:ℝ)]

lemma sparse_price (n j : ℕ) :
    81*n*(j*target j) ≤ 32*(j:ℝ)^2*toll (n+1) := by
  have h : (weight j:ℝ) ≤ 32*j := by exact_mod_cast short j
  have ht : target j ≤ 2*9.87*j := by
    unfold target
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg π),
      mul_le_mul_of_nonneg_left pi_price (Nat.cast_nonneg (α := ℝ) j)]
  have hp : 0 ≤ (n:ℝ)*j^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (n:ℝ)*j by positivity),
    mul_le_mul_of_nonneg_left (high_late n) (sq_nonneg (j:ℝ)),hp]

theorem cumulative (hu : Body U) (hj : 1 ≤ j) (hjn : j < n)
    (hh : toll n ≤ eigen U n) : j*target j ≤ total (eigen U) j := by
  obtain _|n := n
  · omega
  have hc : Endpoint.S.Core H K :=
    coordinateCore (fun _ _ => rfl) Expansion.coordinates
  obtain ⟨h₁,h₂⟩ := (hc.exhaustion hu).shifted hj (show j ≤ n by omega)
  rcases le_total (16*j) (9*n) with h|h
  · have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply le_of_mul_le_mul_left _ (show 0 < 81*(n:ℝ) by positivity)
    exact (sparse_price n j).trans
      ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 32*(j:ℝ)^2)).trans (h₂ h))
  have hs : 6*j*target j ≤ (3*(j:ℝ)-n)*toll (n+1) := by
    rcases lt_or_ge j 20 with hl|hl
    · exact finite_price hl (by omega) h
    · exact dense_price hl (by omega) h
  have h₃ : 0 ≤ 3*(j:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast (show n ≤ 3*j by omega))
  change (3*j-(n:ℝ))*eigen U (n+1) ≤ 6*total (eigen U) j at h₁
  linarith only [hs,mul_le_mul_of_nonneg_left hh h₃,h₁]

end FlatContainers.Plane.Dirichlet.TwoShapes.Cap
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.dense_table
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.cumulative
end


/-!
Count the initial rows by integer square roots and certify them
by kernel reduction. Doubling each axis then covers every
remaining rank. The one-order margin compensates for rounding.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes.Cap
open Real MeasureTheory Set Filter Variational Sob Metric Riesz
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

open _root_.FlatContainers.Plane.Dirichlet.TwoShapes.Lattice Finset

def width (g r q : ℕ) := Nat.sqrt (r-g*q^2)

def mass (g r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => mass g r k + width g r (k+1)

def tiles (g r : ℕ) : ℕ → Finset PairN
  | 0 => ∅
  | k+1 => tiles g r k ∪ (Finset.Icc 1 (width g r (k+1)) ×ˢ ({k+1} : Finset ℕ))

lemma tile_bound (g r k : ℕ) (p : PairN) (hp : p ∈ tiles g r k) :
    Box.positive p ∧ p.2 ≤ k ∧ p.1^2+g*p.2^2 ≤ r := by
  induction k with
  | zero => simp [tiles] at hp
  | succ k ih =>
    rw [tiles,Finset.mem_union,Finset.mem_product,Finset.mem_singleton,Finset.mem_Icc] at hp
    rcases hp with h|⟨⟨hx,hx'⟩,hy⟩
    · obtain ⟨hb,hk,hr⟩ := ih h
      exact ⟨hb,hk.trans (Nat.le_succ _),hr⟩
    have hh : p.1^2 ≤ r-g*(k+1)^2 := Nat.le_sqrt'.mp hx'
    have h : 0 < p.1^2 := by positivity
    rw [hy]
    exact ⟨⟨hx,by omega⟩,le_rfl,by omega⟩

lemma tile_size (g r k : ℕ) : (tiles g r k).card = mass g r k := by
  induction k with
  | zero => simp [mass,tiles]
  | succ k ih =>
    have hd : Disjoint (tiles g r k) (Finset.Icc 1 (width g r (k+1)) ×ˢ ({k+1} : Finset ℕ)) := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp h
      have hb := (tile_bound _ _ _ _ hp).2.1
      have he := Finset.mem_singleton.mp (Finset.mem_product.mp h).2
      omega
    rw [tiles,card_union_of_disjoint hd,ih]
    simp [mass]

lemma from_rows (g r k : ℕ) (h : j ≤ mass g r k) :
    Supply (fun p => p.1^2+g*p.2^2) j r := by
  refine ⟨tiles g r k,(tile_size g r k).symm ▸ h,?_⟩
  intro p hp
  obtain ⟨hb,_,hr⟩ := tile_bound _ _ _ _ hp
  exact ⟨hb,hr⟩

set_option maxHeartbeats 1800000 in
lemma square_table : ∀ i : Fin 85, 22 ≤ i.val → i.val ≤ mass 1 (27*(i.val-1)/16) 12 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma initial_table : ∀ i : Fin 43, 5 ≤ i.val →
    (i.val < 22 → i.val ≤ mass 1 (weight i.val/16) 12) ∧
    i.val ≤ mass 4 (weight i.val/8) 12 := by
  decide +kernel

def step₁ (p : PairN) : PairN := (p.1,2*p.2)
def step₂ (p : PairN) : PairN := (p.1,2*p.2-1)

lemma twice {N : ℕ} (h : Supply wide j N) : Supply score (2*j) N := by
  obtain ⟨A,hA,hp⟩ := h
  have he : Set.InjOn step₁ A := by
    rintro ⟨x,y⟩ _ ⟨z,w⟩ _ h
    simp [step₁] at h
    exact Prod.ext h.1 h.2
  have ho : Set.InjOn step₂ A := by
    rintro ⟨x,y⟩ hx ⟨z,w⟩ hz h
    have hl : 1 ≤ y := (hp _ hx).1.2
    have hr : 1 ≤ w := (hp _ hz).1.2
    simp [step₂] at h
    exact Prod.ext h.1 (show y = w by omega)
  have hd : Disjoint (A.image step₁) (A.image step₂) := by
    refine Finset.disjoint_left.mpr ?_
    intro p he ho
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp ho
    have hl := (hp _ hy).1.2
    have hh : 2*y.2-1 = 2*x.2 := congrArg Prod.snd hy'
    omega
  refine ⟨A.image step₁ ∪ A.image step₂,?_,?_⟩
  · rw [card_union_of_disjoint hd,card_image_of_injOn he,card_image_of_injOn ho]
    omega
  intro p h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨h1,h2⟩,h3⟩ := hp x hx
    refine ⟨⟨h1,show 1 ≤ 2*x.2 by omega⟩,?_⟩
    change x.1^2+(2*x.2)^2 ≤ N
    unfold wide at h3
    nlinarith
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨h1,h2⟩,h3⟩ := hp x hx
    refine ⟨⟨h1,show 1 ≤ 2*x.2-1 by omega⟩,?_⟩
    change x.1^2+(2*x.2-1)^2 ≤ N
    unfold wide at h3
    nlinarith [Nat.pow_le_pow_left (Nat.sub_le (2*x.2) 1) 2]

lemma rows_square {r : ℕ} (h : j ≤ mass 1 r 12) : Supply score j r := by
  have hh := from_rows 1 r 12 h
  simp only [one_mul] at hh
  exact hh

theorem uniform_square (hj : 22 ≤ j) : Supply score j (27*(j-1)/16) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_or_ge j 85 with hh|hh
    · exact rows_square (square_table ⟨j,hh⟩ hj)
    let m := (j+3)/4
    have hm : 22 ≤ m := by unfold m; omega
    obtain ⟨A,hA,hp⟩ := twice (Lattice.copy (ih m (by unfold m; omega) hm))
    refine ⟨A,by unfold m at *; omega,fun p h => ⟨(hp p h).1,(hp p h).2.trans ?_⟩⟩
    unfold m
    omega

theorem supplies (hj : 5 ≤ j) :
    Supply score j (weight j/16) ∧ Supply wide j (weight j/8) := by
  constructor
  · rcases lt_or_ge j 22 with h|h
    · exact rows_square ((initial_table ⟨j,by omega⟩ hj).1 h)
    obtain ⟨A,hA,hp⟩ := uniform_square h
    refine ⟨A,hA,fun p h => ⟨(hp p h).1,(hp p h).2.trans ?_⟩⟩
    rw [weight,ite_eq_right (by omega)]
    omega
  · rcases lt_or_ge j 43 with h|h
    · exact from_rows 4 _ 12 (initial_table ⟨j,h⟩ hj).2
    let m := (j+1)/2
    have hm : 22 ≤ m := by unfold m; omega
    obtain ⟨A,hA,hp⟩ := Lattice.copy (uniform_square hm)
    refine ⟨A,by unfold m at *; omega,fun p h => ⟨(hp p h).1,(hp p h).2.trans ?_⟩⟩
    rw [weight,ite_eq_right (by omega)]
    unfold m
    omega

end FlatContainers.Plane.Dirichlet.TwoShapes.Cap
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.square_table
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.initial_table
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.supplies
end


/-!
Comparison with the actual variational levels of the two test
rectangles. The first four orders use either the square or a
compensating estimate when the second order is low.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes.Cap
open Real MeasureTheory Set Filter Variational Sob Metric Riesz
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

lemma ranked (hu : Body U) (hj : 1 ≤ j) (hjn : j < n)
    (hh : toll n ≤ eigen U n) : target j ≤ eigen U j := by
  have ht := cumulative hu hj hjn hh
  have hm : total (eigen U) j ≤ ∑ _ ∈ Finset.range j, eigen U j :=
    Finset.sum_le_sum fun _ h => ordered hu (Finset.mem_range.mp h)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hm
  exact le_of_mul_le_mul_left (ht.trans hm) (by exact_mod_cast hj : 0 < (j:ℝ))

lemma first_terms (hu : Body U) (hj : 1 ≤ j) (hjn : j < n)
    (h : j ≤ 4) (hh : toll n ≤ eigen U n) : 2*π^2*j^2 ≤ total (eigen U) j := by
  have ht := cumulative hu hj hjn hh
  rw [target,tiny h] at ht
  push_cast at ht
  linarith only [ht]

lemma first_two (hu : Body U) (hn : 2 < n) (hh : toll n ≤ eigen U n)
    (hl : eigen U 2 < 5*π^2) :
    3*π^2 < eigen U 1 ∧ 4*π^2 ≤ eigen U 2 := by
  have ht := first_terms hu (show 1 ≤ 2 by decide) hn (by decide) hh
  norm_num [total,Finset.sum_range_succ] at ht
  constructor <;> linarith only [ht,hl,ordered hu (show 1 ≤ 2 by decide)]

lemma tail (hu : Body U) (hj : 3 ≤ j) (hjn : j < n) (hlow : j ≤ 4)
    (hh : toll n ≤ eigen U n) (hl : eigen U 2 < 5*π^2) :
    (2*j+2)*π^2 < eigen U j := by
  have h1 := (ordered hu (show 1 ≤ 2 by decide)).trans_lt hl
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  have he : total (eigen U) j = eigen U 1 + eigen U 2 +
      ∑ i ∈ Finset.range m, eigen U (2+i+1) := by
    rw [total,hm,Finset.sum_range_add]
    norm_num [Finset.sum_range_succ]
  have hs : (∑ i ∈ Finset.range m, eigen U (2+i+1)) ≤
      ∑ _ ∈ Finset.range m, eigen U j := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    exact ordered hu (by omega)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have ht := first_terms hu (show 1 ≤ j by omega) hjn hlow hh
  rw [he] at ht
  have hm' : (j:ℝ) = 2+m := by exact_mod_cast hm
  have hp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) m)
  rw [hm'] at ht ⊢
  linarith only [ht,hs,h1,hl,mul_le_mul_of_nonneg_right hp (sq_nonneg π)]

lemma compare_square (hj : 1 ≤ j) (hs : j ≠ 2) :
    eigen (square 1) j ≤ target j := by
  rcases le_or_gt j 4 with h|h
  · rw [target,tiny h]
    push_cast
    linarith only [square_bound hj hs]
  rw [← square_eq]
  refine trials zero_lt_one hj (by unfold target; positivity) (supplies (by omega : 5 ≤ j)).1 ?_
  intro p hp
  have hh : 16*(Lattice.score p:ℝ) ≤ weight j := by
    exact_mod_cast (show 16*Lattice.score p ≤ weight j by omega)
  rw [round_price]
  unfold target
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg π)]

lemma compare_long (hj : 5 ≤ j) : eigen long j ≤ target j := by
  have ht := long_bound (show 1 ≤ j by omega) (supplies hj).2
  have hh : 8*((weight j/8:ℕ):ℝ) ≤ weight j := by
    exact_mod_cast (show 8*(weight j/8) ≤ weight j by omega)
  unfold target
  linarith only [ht,mul_le_mul_of_nonneg_right hh (sq_nonneg π)]

lemma terminal (hn : 1 ≤ n) : eigen (square 1) n < toll n ∧ eigen long n < toll n := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := high_lower n
  have h := mul_le_mul_of_nonneg_left pi_price (Nat.cast_nonneg (α := ℝ) n)
  constructor
  · apply (Endpoint.rectangle hn).trans_lt
    linarith only [h,hl,hp]
  rcases le_or_gt n 2 with he|he
  · interval_cases n
    · norm_num at hl
      linarith only [hl,long_first,pi_price]
    · norm_num at hl
      linarith only [hl,long_second,pi_price]
  linarith only [h,hl,hp,pi_price,long_tail (show 3 ≤ n by omega)]

theorem reference (hu : Body U) (hn : 1 ≤ n) (hh : toll n ≤ eigen U n) :
    ∃ Y, UnitArea Y ∧ (Y = square 1 ∨ Y = long) ∧ eigen Y n < toll n ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  by_cases h : 2 < n ∧ eigen U 2 < 5*π^2
  · refine ⟨long,long_unit,Or.inr rfl,(terminal hn).2,?_⟩
    intro i hi hin
    rcases hin.eq_or_lt with rfl|hin
    · exact (terminal hi).2.le.trans hh
    have hb := first_two hu h.1 hh h.2
    by_cases he : i = 1
    · subst i
      exact long_first.trans (by linarith only [hb.1,sq_nonneg π])
    by_cases he' : i = 2
    · subst i
      exact long_second.trans hb.2
    rcases le_or_gt i 4 with hl|hl
    · have h₃ : 3 ≤ i := by omega
      exact (long_tail h₃).trans (tail hu h₃ hin hl hh h.2).le
    exact (compare_long hl).trans (ranked hu hi hin hh)
  · refine ⟨square 1,unit_square,Or.inl rfl,(terminal hn).1,?_⟩
    intro i hi hin
    rcases hin.eq_or_lt with rfl|hin
    · exact (terminal hi).1.le.trans hh
    by_cases he : i = 2
    · subst i
      have ht := Endpoint.rectangle (show 1 ≤ 2 by decide)
      norm_num at ht
      exact ht.trans (by linarith only [le_of_not_gt (fun hl => h ⟨hin,hl⟩)])
    exact (compare_square hi he).trans (ranked hu hi hin hh)

end FlatContainers.Plane.Dirichlet.TwoShapes.Cap
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.compare_square
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.compare_long
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.Cap.reference
end

