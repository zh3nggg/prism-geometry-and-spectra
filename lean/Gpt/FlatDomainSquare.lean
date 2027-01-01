import Gpt.FlatDomainNear

/-!
The planar packing theorem at an arbitrary square coefficient c > 247/396.
Both cuts are on honest unit-area open sets. In the case of two active
parts the induction is on smaller ranks, at smaller spectral windows.
In the single-part case only two directions are needed.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set
open scoped ENNReal Pointwise

variable {U V X Y Z : Region} {n : ℕ} {a : Bool} {P E θ c : ℝ}

lemma end_width {u v R : ℝ} (hθ : 0 < θ) (hr : 0 < R)
    (hu : θ ≤ u) (hv : θ ≤ v) (hp : P = θ*R) :
    P / Real.sqrt u / Real.sqrt v ≤ R := by
  have hs := Real.sqrt_pos.mpr (hθ.trans_le hu)
  have ht := Real.sqrt_pos.mpr (hθ.trans_le hv)
  rw [div_le_iff₀ ht,div_le_iff₀ hs,hp,mul_assoc,mul_comm θ]
  apply mul_le_mul_of_nonneg_left _ hr.le
  exact (Real.mul_self_sqrt hθ.le).symm.le.trans
    (mul_le_mul (Real.sqrt_le_sqrt hv) (Real.sqrt_le_sqrt hu)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

namespace Spectrum
variable (S : Spectrum)

def Inputs (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Prop :=
  ∀ {U : Region} {n : ℕ} {E : ℝ}, UnitArea U → 1 ≤ n → S.value U n ≤ E →
    ∀ a : Bool, ∀ P : ℝ, 0 < P → S.SectionData U n E a P H K

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma step (data : S.Inputs H K) (ih : S.Smaller n c) (hc : 0 < c)
    (hu : UnitArea U) (hn : 1 ≤ n) (hw : S.value U n ≤ E)
    (hnear : S.Near n θ U) (ha : Bool) (hp : 0 < P) (hprice : Slices.price E ≤ P^2) :
    S.Packed n c E U ∨ ∃ Z, Body Z ∧ Z ⊆ U ∧ θ < area Z ∧
      Thin Z ha P ∧ S.LE n (normal Z) U := by
  obtain ⟨Y,hy,hs,hg,hc'⟩ := S.cut hu hn hw hprice (data hu hn hw ha P hp)
  obtain ⟨X,V,hx,hv,hd,he,hthin,h₁⟩ := S.ground_band hy hg hp
  obtain ⟨r,s,h⟩ := S.ranks hy hx hv hd he h₁ hn
  rcases Nat.eq_zero_or_pos s with hz|hz
  · have hxy : X ⊆ Y := by rw [he]; exact subset_union_left
    have hu' := hxy.trans hs
    have hkeep := S.retain hu.toBody hy hx hc' hxy (h.only_left hx hz)
    exact Or.inr ⟨_,hx,hu',hnear.large hn hu hx hu' hkeep,hthin,smaller_bound hkeep hu hx hu'⟩
  · exact Or.inl (S.pack_pair ih hc hu hn hw hy hs hc' hx (h.right_body hv hz)
      hd he h hz)

lemma two_steps (data : S.Inputs H K) (ih : S.Smaller n c) (hc : 0 < c)
    (hu : UnitArea U) (hn : 1 ≤ n) (hw : S.value U n ≤ E)
    (hθ : 0 < θ) (hθ' : θ < 1) (hp : P = θ*side c E) (hprice : Slices.price E ≤ P^2) :
    S.Packed n c E U := by
  have hr := side_pos hc ((S.positive hu.toBody hn).trans_le hw)
  have hp' : 0 < P := hp.symm ▸ mul_pos hθ hr
  obtain ⟨X,hx,hxu,hmin⟩ := S.approximate (n := n) hu hθ hθ'
  have hex := (hxu n hn le_rfl).trans hw
  refine Packed.mono ?_ hxu
  rcases S.step data ih hc hx hn hex hmin false hp' hprice with h|⟨Y,hy,_,hyl,hyb,hyx⟩
  · exact h
  have hey := (hyx n hn le_rfl).trans hex
  refine Packed.mono ?_ hyx
  rcases S.step data ih hc (normal_unit hy) hn hey (hmin.mono hθ hn hyx) true hp' hprice with
    h|⟨Z,hz,hs,hzl,hzb,hzy⟩
  · exact h
  have h₁ : Thin (normal Z) false (side c E) :=
    (((hyb.normal hy).mono hs le_rfl).normal hz).mono Subset.rfl
      (end_width hθ hr hyl.le hzl.le hp)
  have h₂ : Thin (normal Z) true (side c E) := by
    refine (hzb.normal hz).mono Subset.rfl ?_
    have hb := end_width hθ hr hθ'.le hzl.le hp
    simpa only [Real.sqrt_one,div_one] using hb
  obtain ⟨v,hfit⟩ := fit h₁ h₂
  refine ⟨_,(normal_unit hz).translate v,hfit,?_⟩
  intro i hi hin
  rw [S.translate v (normal_unit hz).toBody hi]
  exact hzy i hi hin

theorem pack (data : S.Inputs H K) (hc : 247/396 < c)
    (hu : UnitArea U) (hn : 1 ≤ n) (hw : S.value U n ≤ E) : S.Packed n c E U := by
  induction n using Nat.strong_induction_on generalizing U E with
  | ind n ih =>
    have hE := (S.positive hu.toBody hn).trans_le hw
    have hc' : 0 < c := by linarith only [hc]
    let P := side (247/396) E
    have hp : 0 < P := side_pos (by norm_num) hE
    have hr := side_pos hc' hE
    have hlt : P < side c E :=
      Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_right hc hE)
    have hprice : Slices.price E ≤ P^2 := by
      unfold P side Slices.price
      rw [Real.sq_sqrt (by positivity)]
      exact le_of_eq (by ring)
    have hs : S.Smaller n c := fun r hr hr' _ _ hu hw => ih r hr' hu hr hw
    exact S.two_steps data hs hc' hu hn hw (div_pos hp hr)
      ((div_lt_one hr).mpr hlt) (div_mul_cancel₀ _ hr.ne').symm hprice

theorem explicit_square (data : S.Inputs H K)
    (hu : UnitArea U) (hn : 1 ≤ n) (hw : S.value U n ≤ E) :
    ∃ X, UnitArea X ∧ X ⊆ square (Real.sqrt (5*E/8)) ∧
      ∀ j, 1 ≤ j → j ≤ n → S.value X j ≤ S.value U j := by
  obtain ⟨X,hx,hb,hl⟩ := S.pack data (c := 5/8) (by norm_num) hu hn hw
  exact ⟨X,hx,by simpa only [side,div_mul_eq_mul_div] using hb,hl⟩

end Spectrum
end FlatContainers.Plane

#print axioms FlatContainers.Plane.Spectrum.cut
#print axioms FlatContainers.Plane.Spectrum.pack
#print axioms FlatContainers.Plane.Spectrum.explicit_square
