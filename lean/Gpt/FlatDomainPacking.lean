import Gpt.FlatDomainFold
import Gpt.FlatDomainRanks

/-!
Two sets of smaller contributing ranks are replaced by normalized sets
from the induction hypothesis. Their *actual* scaled and translated copies
fit into one square and still satisfy all the ordered inequalities.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set
open scoped ENNReal Pointwise

variable {U V X Y Z : Region} {n r s : ℕ} {a p c E : ℝ}

def side (c E : ℝ) := Real.sqrt (c*E)

lemma side_pos (hc : 0 < c) (hE : 0 < E) : 0 < side c E :=
  Real.sqrt_pos.mpr (mul_pos hc hE)

lemma side_scale (hp : 0 < p) (c E : ℝ) :
    Real.sqrt p * side c (p*E) = p * side c E := by
  unfold side
  rw [mul_left_comm c p E,Real.sqrt_mul hp.le,← mul_assoc,Real.mul_self_sqrt hp.le]

namespace Spectrum
variable (S : Spectrum)

def Packed (n : ℕ) (c E : ℝ) (U : Region) : Prop :=
  ∃ X, UnitArea X ∧ X ⊆ square (side c E) ∧ S.LE n X U

def Smaller (n : ℕ) (c : ℝ) : Prop :=
  ∀ r, 1 ≤ r → r < n → ∀ {U : Region} {E : ℝ},
    UnitArea U → S.value U r ≤ E → S.Packed r c E U

lemma Packed.mono {S : Spectrum} (h : S.Packed n c E U) (hv : S.LE n U V) :
    S.Packed n c E V := by
  obtain ⟨X,hx,hb,hl⟩ := h
  exact ⟨X,hx,hb,hl.trans hv⟩

lemma one_piece (ih : S.Smaller n c) (hr : 1 ≤ r) (hr' : r < n)
    (hu : Body U) (hp : 0 < p) (hua : area U = p*a) (hw : a*S.value U r ≤ E) :
    ∃ X, Body X ∧ area X = p ∧ X ⊆ square (p * side c E) ∧
      ∀ i, 1 ≤ i → i ≤ r → S.value X i ≤ a*S.value U i := by
  have hh : S.value (normal U) r ≤ p*E := by
    rw [S.value_normal hu hr,hua,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hp.le
  obtain ⟨Z,hz,hs,hv⟩ := ih r hr hr' (normal_unit hu) hh
  have hsq := Real.sqrt_pos.mpr hp
  refine ⟨_,hz.toBody.scale hsq,?_,?_,?_⟩
  · rw [area_scale hsq,Real.sq_sqrt hp.le,hz.unit,mul_one]
  · rw [← side_scale hp]
    exact scale_square hs hsq
  · intro i hi hir
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hsq)
    rw [S.scale hz.toBody hsq hi,Real.sq_sqrt hp.le,← mul_assoc,← hua,← S.value_normal hu hi]
    exact hv i hi hir

lemma pre_gain {S : Spectrum} (h : S.Saved U Y n) (hu : UnitArea U) (hy : Y ⊆ U)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : area Y*S.value Y i ≤ S.value U i := by
  have ha := area_mono hu.toRegular hy
  rw [hu.unit] at ha
  exact (h i hi hin).trans
    (mul_le_of_le_one_left (S.positive hu.toBody hi).le (by linarith only [ha]))

lemma smaller_bound {S : Spectrum} (h : S.Saved U Y n) (hu : UnitArea U)
    (hy : Body Y) (hs : Y ⊆ U) : S.LE n (normal Y) U := by
  intro i hi hin
  rw [S.value_normal hy hi]
  exact pre_gain h hu hs i hi hin

lemma pack_pair (ih : S.Smaller n c) (hc : 0 < c)
    (hu : UnitArea U) (hn : 1 ≤ n) (hw : S.value U n ≤ E)
    (hy : Body Y) (hsub : Y ⊆ U) (hsave : S.Saved U Y n)
    (hx : Body X) (hz : Body Z) (hd : Disjoint X Z) (he : Y = X ∪ Z)
    (h : S.Ranks Y X Z n r s) (hs : 1 ≤ s) : S.Packed n c E U := by
  let p := area X / area Y
  let q := area Z / area Y
  have hp : 0 < p := div_pos hx.pos hy.pos
  have hq : 0 < q := div_pos hz.pos hy.pos
  have hpq : p+q=1 := by
    unfold p q
    rw [← add_div,← area_add hx.toRegular hz.toRegular hd,← he,div_self hy.pos.ne']
  have hb : 0 < side c E := side_pos hc ((S.positive hu.toBody hn).trans_le hw)
  have hwy := (pre_gain hsave hu hsub n hn le_rfl).trans hw
  have hr := h.left
  have hrs := h.total
  obtain ⟨A,hA,hva,hsa,hja⟩ := S.one_piece ih hr (by omega) hx hp
    (div_mul_cancel₀ _ hy.pos.ne').symm
    ((mul_le_mul_of_nonneg_left (h.left_value hx) hy.pos.le).trans hwy)
  obtain ⟨B,hB,hvb,hsb,hjb⟩ := S.one_piece ih hs (by omega) hz hq
    (div_mul_cancel₀ _ hy.pos.ne').symm
    ((mul_le_mul_of_nonneg_left (h.right_value hz hs) hy.pos.le).trans hwy)
  let v : Point := (p*side c E,0)
  obtain ⟨hdis,hfit⟩ := stack hsa hsb (mul_pos hp hb) (mul_pos hq hb)
  have hb' := hB.translate v
  have hu' : UnitArea (A ∪ (v +ᵥ B)) := by
    refine ⟨hA.union hb',?_⟩
    rw [area_add hA.toRegular hb'.toRegular hdis,area_translate,hva,hvb,hpq]
  rw [← add_mul,hpq,one_mul] at hfit
  have hcmp := S.replace_parts hy.pos h hx hz hA hb' hdis hja
    (fun i hi his => (S.translate v hB hi).le.trans (hjb i hi his))
  exact ⟨_,hu',hfit,fun i hi hin =>
    (hcmp i hi hin).trans (pre_gain hsave hu hsub i hi hin)⟩

end Spectrum
end FlatContainers.Plane
