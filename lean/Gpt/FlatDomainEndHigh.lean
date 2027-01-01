import Gpt.FlatDomainEndStack

/-!
Sharp use of the cutting coefficient in the plane. If strict
improvement is possible, its last entry supplies the slack in
the packing induction. Otherwise reassemble all components with
no dilation or spectral change at all.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Endpoint
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {U X Y : Region} {j : ℕ} {a : Bool} {E L : ℝ}

theorem alternative (hu : UnitArea U) (hj : 1 ≤ j) :
    ∃ Y, UnitArea Y ∧ Y ⊆ square (Real.sqrt (247*eigen U j/396)) ∧
      ((∀ i, 1 ≤ i → eigen Y i = eigen U i) ∨
       (∀ i, 1 ≤ i → i ≤ j → eigen Y i < eigen U i)) := by
  by_cases hm : Minimal U j
  · obtain ⟨Y,hy,ha,hs,he⟩ := repack hu.toBody hj hm
    rw [hu.unit,one_mul] at hs
    exact ⟨Y,⟨hy,ha.trans hu.unit⟩,hs,Or.inl he⟩
  unfold Minimal at hm
  push Not at hm
  obtain ⟨X,hx,he,hlt⟩ := hm
  have hx' : UnitArea X := ⟨hx,he.trans hu.unit⟩
  have hpos : 0 < eigen X j := S.positive hx hj
  let c := (247*eigen U j/396)/eigen X j
  have hc : 247/396 < c := by
    apply (lt_div_iff₀ hpos).mpr
    linarith only [hlt j hj le_rfl]
  obtain ⟨Y,hy,hs,hb⟩ := S.pack data hc hx' hj (le_refl (eigen X j))
  rw [side,show c*eigen X j = 247*eigen U j/396 from div_mul_cancel₀ _ hpos.ne'] at hs
  exact ⟨Y,hy,hs,Or.inr fun i hi hij => (hb i hi hij).trans_lt (hlt i hi hij)⟩

lemma expand {b d : ℝ} (h : b ≤ d) : square b ⊆ square d :=
  Set.prod_mono (Ioo_subset_Ioo le_rfl h) (Ioo_subset_Ioo le_rfl h)

theorem exact_window (hu : Body U) (hj : 1 ≤ j) (he : area U*eigen U j ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (247*area U*E/396)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i := by
  obtain ⟨X,hx,hb,hh⟩ := alternative (normal_unit hu) hj
  have hl : S.LE j X (normal U) := by
    rcases hh with hh|hh
    · exact fun i hi _ => (hh i hi).le
    · exact fun i hi hij => (hh i hi hij).le
  have hw : eigen (normal U) j ≤ E := (S.value_normal hu hj).le.trans he
  let t := Real.sqrt (area U)
  have ht : 0 < t := Real.sqrt_pos.mpr hu.pos
  refine ⟨_,hx.toBody.scale ht,?_,?_,?_⟩
  · rw [area_scale ht,hx.unit,mul_one]
    exact Real.sq_sqrt hu.pos.le
  · apply (scale_square hb ht).trans
    apply expand
    unfold t
    rw [← Real.sqrt_mul hu.pos.le]
    apply Real.sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left hw hu.pos.le]
  · intro i hi hij
    change S.value (t • X) i ≤ S.value U i
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    rw [S.scale hx.toBody ht hi,show t^2 = area U from Real.sq_sqrt hu.pos.le,
      ← S.value_normal hu hi]
    exact hl i hi hij

theorem upper_window (V E : ℝ) (hj : 1 ≤ j) :
    Order.upper univ V j (Iic E) =
      Order.upper (square (Real.sqrt (247*V*E/396))) V j (Iic E) := by
  refine Order.transport hj (IsLowerSet.Iic E) ?_
  rintro X hx rfl he
  exact exact_window hx hj he

end FlatContainers.Plane.Dirichlet.Endpoint
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.alternative
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.exact_window
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.upper_window
end


/-!
Retain the factor π² in the lattice bound and feed the improved
energy cap to the endpoint window theorem.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Endpoint
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {U X Y : Region} {j : ℕ} {a : Bool} {E L : ℝ}
open Envelope

theorem rectangle (hj : 1 ≤ j) :
    eigen (square 1) j ≤ π^2*(5*(j:ℝ)/2) := by
  have hh := square_count j
  refine (S.mono unit_square.toBody hj hh).trans ?_
  change sine.T.level (modes j).card ≤ _
  apply sine.T.minmax
  refine ⟨by positivity, sine.R j,?_,?_⟩
  · intro x y he
    have hh := sine.ortho j (x-y)
    rw [map_sub,he,sub_self,norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp hh.symm)
  · intro x
    change ‖sine.T.gradient (sine.R j x)‖^2 ≤ _*‖sine.R j x‖^2
    rw [sine.diagonal,sine.ortho,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (mode_price j i) (sq_nonneg _))

theorem ratio (hu : Body U) {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (i:ℝ)*eigen U j ≤ 3*j*eigen U i := by
  have h : S.Core H K := coordinateCore (fun _ _ => rfl) Expansion.coordinates
  exact (h.exhaustion hu).ratio hi hij

def cap (j : ℕ) := 15/2*π^2*j

theorem cheaper (hu : Body U) (hj : 1 ≤ j) (hl : cap j < area U*eigen U j) :
    ∃ Y, Body Y ∧ area Y = area U ∧ area Y*eigen Y j ≤ cap j ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i < eigen U i := by
  let t := Real.sqrt (area U)
  have ht : 0 < t := Real.sqrt_pos.mpr hu.pos
  have he : t^2 = area U := Real.sq_sqrt hu.pos.le
  have ha : area (t • square 1) = area U := by
    rw [area_scale ht,he,unit_square.unit,mul_one]
  refine ⟨_,unit_square.toBody.scale ht,ha,?_,?_⟩
  · rw [ha,← he,scale unit_square.toBody ht]
    unfold cap
    linarith only [rectangle hj,mul_nonneg (sq_nonneg π) (Nat.cast_nonneg (α := ℝ) j)]
  · intro i hi hij
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    rw [scale unit_square.toBody ht,he]
    apply (rectangle hi).trans_lt
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) j)
    have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
    unfold cap at hl
    linarith only [mul_le_mul_of_nonneg_left (ratio hu hi hij) hu.pos.le,
      mul_lt_mul_of_pos_left hl hi']

theorem all_orders (hu : Body U) (hj : 1 ≤ j) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (247*area U*cap j/396)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i := by
  rcases le_or_gt (area U*eigen U j) (cap j) with hh|hh
  · exact exact_window hu hj hh
  obtain ⟨X,hx,ha,hb,hc⟩ := cheaper hu hj hh
  obtain ⟨Y,hy,he,hs,hle⟩ := exact_window hx hj hb
  rw [ha] at hs
  exact ⟨Y,hy,he.trans ha,hs,fun i hi hij => (hle i hi hij).trans (hc i hi hij).le⟩

theorem upper_all (V : ℝ) (hj : 1 ≤ j) :
    Order.upper univ V j univ =
      Order.upper (square (Real.sqrt (247*V*cap j/396))) V j univ := by
  refine Order.transport hj isLowerSet_univ ?_
  rintro X hx rfl _
  exact all_orders hx hj

theorem size (hu : Body U) (hj : 1 ≤ j) (hm : Minimal U j) :
    Spectrum.Size U j (cap j) := by
  apply size_window hu hj hm
  by_contra! h
  obtain ⟨X,hx,ha,_,he⟩ := cheaper hu hj h
  exact hm X hx ha he

end FlatContainers.Plane.Dirichlet.Endpoint
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.rectangle
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.ratio
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.all_orders
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.upper_all
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.size
end
