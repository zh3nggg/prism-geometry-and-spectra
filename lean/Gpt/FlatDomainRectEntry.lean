import Gpt.FlatDomainRectMean
import Gpt.FlatDomainRectTrial

/-!
Select a square or a 2:1 rectangle for the whole spectral vector.
The square misses its linear estimate only at the second index.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

def long : Region := rectangle (Real.sqrt 2)
lemma long_unit : UnitArea long := unit (by norm_num : 0 < Real.sqrt 2)

lemma square_eq : rectangle 1 = square 1 := by
  have he : ⇑(stretch 1) = id := by
    funext z
    ext <;> simp [stretch,Matrix.toLin_finTwoProd_apply]
  rw [rectangle,he,Set.image_id]

lemma round_price (p : Lattice.PairN) : price 1 p = (Lattice.score p:ℝ)*π^2 := by
  simp [price,Box.omega,Box.freq,Lattice.score]
  ring

lemma long_price (p : Lattice.PairN) :
    price (Real.sqrt 2) p = (Lattice.wide p:ℝ)*π^2/2 := by
  simp [price,Box.omega,Box.freq,Lattice.wide]
  ring

lemma square_bound (hj : 1 ≤ j) (hn : j ≠ 2) :
    eigen (square 1) j ≤ 2*π^2*j := by
  rw [← square_eq]
  refine trials zero_lt_one hj (by positivity) (Lattice.square hj hn) ?_
  intro p hp
  have hh : (Lattice.score p:ℝ) ≤ 2*j := by exact_mod_cast hp
  rw [round_price]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg π)]

lemma long_bound {N : ℕ} (hj : 1 ≤ j) (hs : Lattice.Supply Lattice.wide j N) :
    eigen long j ≤ (N:ℝ)*π^2/2 := by
  refine trials (show 0 < Real.sqrt 2 by positivity) hj (by positivity) hs ?_
  intro p hp
  have hh : (Lattice.wide p:ℝ) ≤ N := by exact_mod_cast hp
  rw [long_price]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg π)]

lemma long_first : eigen long 1 ≤ 5*π^2/2 := by
  simpa using long_bound (show 1 ≤ 1 by decide) (Lattice.horizontal 1)

lemma long_second : eigen long 2 ≤ 4*π^2 := by
  have h := long_bound (show 1 ≤ 2 by decide) (Lattice.horizontal 2)
  norm_num at h
  linarith only [h]

lemma long_tail (hj : 3 ≤ j) : eigen long j ≤ (2*j+2)*π^2 := by
  have h := long_bound (show 1 ≤ j by omega) (Lattice.rectangle hj)
  push_cast at h
  linarith only [h]

theorem reference (hu : Body U) (hn : 1 ≤ n) (hh : high n ≤ eigen U n) :
    ∃ Y, UnitArea Y ∧ (Y = square 1 ∨ Y = long) ∧ eigen Y n < high n ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases h : 2 ≤ n ∧ eigen U 2 < 5*π^2
  · have hb := first_two hu h.1 hh h.2
    have hc (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : eigen long i ≤ eigen U i := by
      by_cases he : i = 1
      · subst i
        exact long_first.trans (by linarith only [hb.1,sq_nonneg π])
      by_cases he' : i = 2
      · subst i
        exact long_second.trans hb.2
      have hi' : 3 ≤ i := by omega
      exact (long_tail hi').trans (tail hu hi' hin hh h.2).le
    refine ⟨long,long_unit,Or.inr rfl,?_,hc⟩
    unfold high
    by_cases he : n = 2
    · subst n
      norm_num
      linarith only [long_second,sq_pos_of_pos pi_pos]
    have hn' : 3 ≤ n := by omega
    have hn'' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [long_tail hn',mul_le_mul_of_nonneg_right hn'' (sq_nonneg π),sq_pos_of_pos pi_pos]
  · have he (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : eigen (square 1) i ≤ eigen U i := by
      by_cases hs : i = 2
      · subst i
        have ht := Endpoint.rectangle (show 1 ≤ 2 by decide)
        norm_num at ht
        exact ht.trans (by linarith only [le_of_not_gt (fun hl => h ⟨hin,hl⟩)])
      apply (square_bound hi hs).trans
      apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) from hn')
      unfold high at hh
      linarith only [Endpoint.ratio hu hi hin,
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) i)]
    refine ⟨square 1,unit_square,Or.inl rfl,?_,he⟩
    apply (Endpoint.rectangle hn).trans_lt
    unfold high
    linarith only [mul_pos (sq_pos_of_pos pi_pos) hn']

end FlatContainers.Plane.Dirichlet.TwoShapes
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.square_bound
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.long_tail
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.reference
end


/-!
Physical replacement and minimizing size using the adaptive
reference bound. The same choice works for every prefix in a
finite-rank trivial complex bundle.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

theorem cheaper (hu : Body U) (hn : 1 ≤ n) (hl : high n < area U*eigen U n) :
    ∃ Y, Body Y ∧ area Y = area U ∧ area Y*eigen Y n < high n ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i < eigen U i := by
  let t := Real.sqrt (area U)
  have ht : 0 < t := Real.sqrt_pos.mpr hu.pos
  have he : t^2 = area U := Real.sq_sqrt hu.pos.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < high n := by unfold high; positivity
  have hU : 0 < eigen U n := Endpoint.S.positive hu hn
  let s := Real.sqrt (eigen U n/high n)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hU hp)
  have hsq : s^2*high n = eigen U n := by
    unfold s
    rw [Real.sq_sqrt (div_pos hU hp).le,div_mul_cancel₀ _ hp.ne']
  have hb : high n ≤ eigen (s • U) n :=
    le_of_mul_le_mul_left ((hsq.trans (scale hu hs n).symm).le) (sq_pos_of_pos hs)
  have hst : 1 < t^2*s^2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [one_mul,mul_assoc,hsq,he]
    exact hl
  obtain ⟨X,hx,_,hb,hc⟩ := reference (hu.scale hs) hn hb
  have ha : area (t • X) = area U := by
    rw [area_scale ht,he,hx.unit,mul_one]
  refine ⟨_,hx.toBody.scale ht,ha,?_,?_⟩
  · rw [ha,← he,scale hx.toBody ht]
    exact hb
  · intro i hi hin
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    rw [scale hx.toBody ht]
    apply (hc i hi hin).trans_lt
    apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
    rw [scale hu hs]
    have hi' : 0 < eigen U i := Endpoint.S.positive hu hi
    linarith only [mul_lt_mul_of_pos_right hst hi']

theorem all_orders (hu : Body U) (hn : 1 ≤ n) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (247*area U*high n/396)) ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  rcases le_or_gt (area U*eigen U n) (high n) with hh|hh
  · exact Endpoint.exact_window hu hn hh
  obtain ⟨X,hx,ha,hb,hc⟩ := cheaper hu hn hh
  obtain ⟨Y,hy,he,hs,hle⟩ := Endpoint.exact_window hx hn hb.le
  rw [ha] at hs
  exact ⟨Y,hy,he.trans ha,hs,fun i hi hin => (hle i hi hin).trans (hc i hi hin).le⟩

theorem upper_all (V : ℝ) (hn : 1 ≤ n) :
    Order.upper univ V n univ =
      Order.upper (square (Real.sqrt (247*V*high n/396))) V n univ := by
  refine Order.transport hn isLowerSet_univ ?_
  rintro X hx rfl _
  exact all_orders hx hn

theorem size (hu : Body U) (hn : 1 ≤ n) (hm : Endpoint.Minimal U n) :
    Spectrum.Size U n (high n) := by
  apply size_window hu hn hm
  by_contra! h
  obtain ⟨X,hx,ha,_,he⟩ := cheaper hu hn h
  exact hm X hx ha he

open Envelope

theorem vector (hu : Body U) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ Y, Body Y ∧ area Y = area U ∧
      Y ⊆ square (Real.sqrt (247*area U*high (index d k)/396)) ∧
      ∀ i, 1 ≤ i → i ≤ k → Vector.level d Y i ≤ Vector.level d U i := by
  obtain ⟨Y,hy,ha,hs,hle⟩ := all_orders hu
    (show 1 ≤ index d k from (index_bounds (d := d) hk).1.trans (index_bounds hk).2)
  refine ⟨Y,hy,ha,hs,?_⟩
  intro i hi hik
  rw [Vector.repeated hy hd hi,Vector.repeated hu hd hi]
  exact hle _ (index_bounds hik).1 (index_bounds hik).2

theorem vector_upper (V : ℝ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    Vector.upperSet d univ V k univ =
      Vector.upperSet d (square (Real.sqrt (247*V*high (index d k)/396))) V k univ := by
  rw [Vector.bridge hd hk,Vector.bridge hd hk,upper_all V (show 1 ≤ index d k from Nat.succ_pos _)]

end FlatContainers.Plane.Dirichlet.TwoShapes
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.cheaper
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.all_orders
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.upper_all
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.size
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.vector
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.vector_upper
end
