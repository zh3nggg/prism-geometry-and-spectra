import Gpt.FlatDomainSlimPruning
import Gpt.FlatDomainRectEntry

/-!
The energy cap is fixed during both operations. The two retained
areas independently exceed the prescribed ratio, so the two
normalizations fit the final square without changing the rank.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U X Y : Region} {P E L R θ σ : ℝ} {n : ℕ}

theorem two (hu : UnitArea U) (hn : 1 ≤ n) (he : S.value U n < E)
    (hR : Real.sqrt (Footprint.allowance (arcs E - 1)) < R) :
    ∃ Y, UnitArea Y ∧ Y ⊆ square R ∧ S.LE n Y U := by
  obtain ⟨L,hL,hLR⟩ := exists_between hR
  have hl := (Real.sqrt_nonneg _).trans_lt hL
  have hr := hl.trans hLR
  let θ := L/R
  have hθ : 0 < θ := div_pos hl hr
  have hθ' : θ < 1 := (div_lt_one hr).mpr hLR
  have hL' : L = θ*R := (div_mul_cancel₀ _ hr.ne').symm
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hθ'
  obtain ⟨W,hw,hwc,hnear⟩ := S.approximate (n := n) hu (hθ.trans hσ) hσ'
  obtain ⟨V,hv,ha,hs,hc⟩ := exact_window hw.toBody hn
    (le_refl (area W*eigen W n))
  have hv' : UnitArea V := ⟨hv,ha.trans hw.unit⟩
  have hc' : S.LE n V W := hc
  have H := hnear.mono (hθ.trans hσ) hn hc'
  have H' := hc'.trans hwc
  have hvE := (H' n hn le_rfl).trans_lt he
  have hbox {b : ℝ} (h : V ⊆ square b) : Thin V false b ∧ Thin V true b := by
    refine ⟨⟨0,fun _ hz => ?_⟩,⟨0,fun _ hz => ?_⟩⟩ <;> rw [zero_add]
    · exact (h hz).1
    · exact (h hz).2
  obtain ⟨X,hx,hx',hxv,h₁,h₂⟩ :=
    step hv' hn hvE (hbox hs).1 (hbox hs).2 hL hθ hσ hσ' H
  have hrot : (0:ℝ)^2+1^2 = 1 := by norm_num
  have ht := (normal_unit hx).rotate hrot
  have ht' : S.LE n (rot 0 1 '' normal X) (normal X) :=
    fun _ hi _ => (isotropic 0 1 hrot (normal_unit hx) _ hi).le
  have htv := ht'.trans hxv
  obtain ⟨hl,hr'⟩ := turn (h₁.normal hx) (h₂.normal hx)
  obtain ⟨Y,hy,hy',hyt,h₃,h₄⟩ := step ht hn ((htv n hn le_rfl).trans_lt hvE)
    hl hr' hL hθ hσ hσ' (H.mono (hθ.trans hσ) hn htv)
  have hy₁ : Thin (normal Y) false R := by
    refine (h₃.normal hy).mono Subset.rfl ?_
    simpa only [Real.sqrt_one,div_one] using end_width hθ hr hθ'.le hy'.le hL'
  have hy₂ : Thin (normal Y) true R :=
    (h₄.normal hy).mono Subset.rfl (end_width hθ hr hx'.le hy'.le hL')
  obtain ⟨v,hfit⟩ := fit hy₁ hy₂
  refine ⟨_,(normal_unit hy).translate v,hfit,?_⟩
  intro i hi hin
  rw [S.translate v (normal_unit hy).toBody hi]
  exact ((hyt.trans htv).trans H') i hi hin

theorem staircase (hu : UnitArea U) (hn : 1 ≤ n) (he : S.value U n ≤ E)
    (hR : Real.sqrt (Footprint.allowance (Footprint.quota E)) < R) :
    ∃ Y, UnitArea Y ∧ Y ⊆ square R ∧ S.LE n Y U := by
  let k := Footprint.quota E
  let F : ℝ := 12*((k+1:ℕ):ℝ)
  have h : E < F := by
    have hh : E/12 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold F
    push_cast
    linarith only [hh]
  have hh : arcs F - 1 = k := by
    rw [arcs,show F/12 = ((k+1:ℕ):ℝ) by unfold F; ring,Nat.ceil_natCast]
    omega
  exact two hu hn (he.trans_lt h) (by rwa [hh])

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.two
#print axioms FlatContainers.Plane.Slim.staircase
end


/-!
Physical-area form, including the integer staircase at a closed
energy window. The same domain improves the entire initial list.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Dirichlet.Endpoint
open scoped ENNReal Topology Pointwise

variable {U : Region} {P E L R V : ℝ} {n : ℕ}

theorem scaled (hu : Body U) (hn : 1 ≤ n) (he : area U*eigen U n ≤ E)
    (hR : Real.sqrt (Footprint.allowance (Footprint.quota E)) < R) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (area U)*R) ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  have hw : S.value (normal U) n ≤ E := (S.value_normal hu hn).le.trans he
  obtain ⟨X,hx,hb,hl⟩ := staircase (normal_unit hu) hn hw hR
  let t := Real.sqrt (area U)
  have ht : 0 < t := Real.sqrt_pos.mpr hu.pos
  refine ⟨_,hx.toBody.scale ht,?_,scale_square hb ht,?_⟩
  · rw [area_scale ht,hx.unit,mul_one]
    exact Real.sq_sqrt hu.pos.le
  · intro i hi hin
    change S.value (t • X) i ≤ S.value U i
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    rw [S.scale hx.toBody ht hi,show t^2 = area U from Real.sq_sqrt hu.pos.le,
      ← S.value_normal hu hi]
    exact hl i hi hin

def budget (E : ℝ) : ℝ := 5*(Footprint.quota E:ℝ)

lemma energy (hu : Body U) (hn : 1 ≤ n) (he : area U*eigen U n ≤ E) : 18 ≤ E :=
  (S.fk hu).trans ((mul_le_mul_of_nonneg_left (S.mono hu le_rfl hn) hu.pos.le).trans he)

lemma budget_le (he : 18 ≤ E) : budget E ≤ 5*E/12 := by
  unfold budget
  linarith only [show (Footprint.quota E:ℝ) ≤ E/12 from Nat.floor_le (by linarith only [he])]

theorem window (hu : Body U) (hn : 1 ≤ n) (he : area U*eigen U n ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (area U*budget E)) ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  have hk := Footprint.ceiling (energy hu hn he)
  have h : 0 ≤ Footprint.allowance (Footprint.quota E) := by
    have hh := Family.Aperture.cost_pos
    unfold Footprint.allowance Family.Aperture.improved
    positivity
  rw [Real.sqrt_mul hu.pos.le]
  exact scaled hu hn he (Real.sqrt_lt_sqrt h (Footprint.allowance_lt hk))

theorem linear (hu : Body U) (hn : 1 ≤ n) (he : area U*eigen U n ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/12)) ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  obtain ⟨Y,hy,ha,hs,hc⟩ := window hu hn he
  refine ⟨Y,hy,ha,hs.trans (expand (Real.sqrt_le_sqrt ?_)),hc⟩
  linarith only [mul_le_mul_of_nonneg_left (budget_le (energy hu hn he)) hu.pos.le]

theorem upper_window (V E : ℝ) (hn : 1 ≤ n) :
    Order.upper univ V n (Iic E) =
      Order.upper (square (Real.sqrt (V*budget E))) V n (Iic E) := by
  refine Order.transport hn (IsLowerSet.Iic E) ?_
  rintro X hx rfl he
  exact window hx hn he

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.scaled
#print axioms FlatContainers.Plane.Slim.window
#print axioms FlatContainers.Plane.Slim.linear
#print axioms FlatContainers.Plane.Slim.upper_window
end


/-!
Use the two reference shapes for a window independent of the
starting domain. A vector level of rank d reads the scalar entry
with index rounded up after division by d.
-/
noncomputable section
namespace FlatContainers.Plane.Slim

open Real MeasureTheory Set Filter Sections Slices Dirichlet Envelope
open scoped ENNReal Topology Pointwise

variable {U : Region} {P E L R V : ℝ} {n k d : ℕ}

theorem all_orders (hu : Body U) (hn : 1 ≤ n) :
    ∃ Y, Body Y ∧ area Y = area U ∧
      Y ⊆ square (Real.sqrt (area U*budget (TwoShapes.high n))) ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  rcases le_or_gt (area U*eigen U n) (TwoShapes.high n) with hh|hh
  · exact window hu hn hh
  obtain ⟨X,hx,ha,hb,hc⟩ := TwoShapes.cheaper hu hn hh
  obtain ⟨Y,hy,he,hs,hle⟩ := window hx hn hb.le
  rw [ha] at hs
  exact ⟨Y,hy,he.trans ha,hs,fun i hi hin => (hle i hi hin).trans (hc i hi hin).le⟩

lemma high_le (hn : 1 ≤ n) : budget (TwoShapes.high n) ≤ 5*π^2*n/2 := by
  have hh : 18 ≤ TwoShapes.high n := by
    unfold TwoShapes.high
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hh := Real.pi_gt_three
    linarith only [pow_lt_pow_left₀ hh (by norm_num) (by decide : (2:ℕ) ≠ 0),
      mul_le_mul_of_nonneg_left h (sq_nonneg π)]
  exact (budget_le hh).trans_eq (by unfold TwoShapes.high; ring)

theorem universal (hu : Body U) (hn : 1 ≤ n) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*π^2*area U*n/2)) ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  obtain ⟨Y,hy,ha,hs,hc⟩ := all_orders hu hn
  refine ⟨Y,hy,ha,hs.trans (Dirichlet.Endpoint.expand (Real.sqrt_le_sqrt ?_)),hc⟩
  linarith only [mul_le_mul_of_nonneg_left (high_le hn) hu.pos.le]

theorem upper_all (V : ℝ) (hn : 1 ≤ n) :
    Order.upper univ V n univ =
      Order.upper (square (Real.sqrt (V*budget (TwoShapes.high n)))) V n univ := by
  refine Order.transport hn isLowerSet_univ ?_
  rintro X hx rfl _
  exact all_orders hx hn

theorem vector_window (hu : Body U) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (he : area U*Vector.level d U k ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (area U*budget E)) ∧
      ∀ i, 1 ≤ i → i ≤ k → Vector.level d Y i ≤ Vector.level d U i := by
  rw [Vector.repeated hu hd hk] at he
  obtain ⟨Y,hy,ha,hs,hle⟩ := window hu (show 1 ≤ index d k from Nat.succ_pos _) he
  refine ⟨Y,hy,ha,hs,?_⟩
  intro i hi hik
  rw [Vector.repeated hy hd hi,Vector.repeated hu hd hi]
  exact hle _ (index_bounds hik).1 (index_bounds hik).2

theorem vector_all (hu : Body U) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ Y, Body Y ∧ area Y = area U ∧
      Y ⊆ square (Real.sqrt (area U*budget (TwoShapes.high (index d k)))) ∧
      ∀ i, 1 ≤ i → i ≤ k → Vector.level d Y i ≤ Vector.level d U i := by
  obtain ⟨Y,hy,ha,hs,hle⟩ := all_orders hu (show 1 ≤ index d k from (index_bounds (d := d) hk).1.trans (index_bounds hk).2)
  refine ⟨Y,hy,ha,hs,?_⟩
  intro i hi hik
  rw [Vector.repeated hy hd hi,Vector.repeated hu hd hi]
  exact hle _ (index_bounds hik).1 (index_bounds hik).2

theorem vector_upper_window (V E : ℝ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    Vector.upperSet d univ V k (Iic E) =
      Vector.upperSet d (square (Real.sqrt (V*budget E))) V k (Iic E) := by
  rw [Vector.bridge hd hk,Vector.bridge hd hk,upper_window V E (show 1 ≤ index d k from Nat.succ_pos _)]

theorem vector_upper_all (V : ℝ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    Vector.upperSet d univ V k univ =
      Vector.upperSet d (square (Real.sqrt (V*budget (TwoShapes.high (index d k))))) V k univ := by
  rw [Vector.bridge hd hk,Vector.bridge hd hk,upper_all V (show 1 ≤ index d k from Nat.succ_pos _)]

end FlatContainers.Plane.Slim
#print axioms FlatContainers.Plane.Slim.all_orders
#print axioms FlatContainers.Plane.Slim.universal
#print axioms FlatContainers.Plane.Slim.upper_all
#print axioms FlatContainers.Plane.Slim.vector_window
#print axioms FlatContainers.Plane.Slim.vector_all
#print axioms FlatContainers.Plane.Slim.vector_upper_window
#print axioms FlatContainers.Plane.Slim.vector_upper_all
