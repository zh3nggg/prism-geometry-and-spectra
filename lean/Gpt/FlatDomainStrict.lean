import Gpt.FlatDomainMinimal

/-!
A component of a strictly unimprovable vector cannot be made uniformly
cheaper at all indices through the terminal threshold of the whole set.
This includes the entire terminal cluster of that component.
-/
noncomputable section
namespace FlatContainers.Plane.Spectrum
open Real MeasureTheory Set Sections Variational
open scoped ENNReal Pointwise

variable {U V X Y Z : Region} {n i : ℕ} {a : Bool} {P E b : ℝ} {S : Spectrum}
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def Discount (S : Spectrum) (n : ℕ) (U V : Region) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ i, 1 ≤ i → i ≤ n →
    S.value V i ≤ b*S.value U i

lemma gain (data : S.Inputs H K) (hu : UnitArea U)
    (hn : 1 ≤ n) (hw : S.value U n ≤ E) (hp : 0 < P) (hprice : Slices.price E ≤ P^2)
    (hg : ¬ Gap U a P) : ∃ V, UnitArea V ∧ S.Discount n U V := by
  obtain ⟨F,hF⟩ := (data hu hn hw a P hp).resolve_left hg
  have hv (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) : 18 ≤ S.value U j ∧ S.value U j ≤ E :=
    ⟨(S.lower hu).trans (S.mono hu.toBody le_rfl hj),
      (S.mono hu.toBody hj hj').trans hw⟩
  have ho : MonotoneOn (S.value U) (Icc 1 n) :=
    fun _ hi _ _ hij => S.mono hu.toBody hi.1 hij
  obtain ⟨p,he,t,ht,hall⟩ := common_vector (f := F.f) H K ((hv n hn le_rfl).1.trans hw)
    (by rwa [F.period])
  have hy := F.body hu.toBody ht
  obtain ⟨T,hw,hc⟩ := hF p he t ht.positive hy
  let m := mass F.f.occupied p.δ t
  refine ⟨_,normal_unit hy,1-m/100,?_,?_,?_⟩
  · unfold m
    linarith only [ht.survives]
  · unfold m
    linarith only [ht.removed]
  intro i hi hin
  rw [S.value_normal hy hi,F.area_survivor,← hw i hi hin]
  exact (hall n (S.value U) T hv ho hc i hi hin).2

lemma Minimal.block (h : S.Minimal n U) (data : S.Inputs H K)
    (hu : Body U) (hn : 1 ≤ n) (hx : Body X) (hy : Regular Y)
    (hd : Disjoint X Y) (he : U = X ∪ Y)
    (hv : UnitArea V) (hb : S.Discount (S.count X (S.value U n)) (normal X) V) : False := by
  obtain ⟨b,hb,hb',hle⟩ := hb
  let c := Real.sqrt (b*area X)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos hb hx.pos)
  have hsq : c^2 = b*area X := Real.sq_sqrt (mul_pos hb hx.pos).le
  have hl : S.LE (S.count X (S.value U n)) (c • V) X := by
    intro i hi hin
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
    rw [S.scale hv.toBody hc hi,hsq,mul_assoc,← S.value_normal hx hi]
    exact hle i hi hin
  have hm := hv.toBody.scale hc
  have ha := h.part data hu hn hx.toRegular hy hd he hm.toRegular (hl.covers hx hm)
  rw [area_scale hc,hsq,hv.unit,mul_one] at ha
  exact (mul_lt_of_lt_one_left hx.pos hb').not_ge ha

lemma Minimal.cap (h : S.Minimal n U) (core : S.Core H K) (sine : S.Sine H K)
    (hu : Body U) (hn : 1 ≤ n) : area U * S.value U n < 75*(n:ℝ) := by
  by_contra! hlarge
  let c := Real.sqrt (area U)
  have hc : 0 < c := Real.sqrt_pos.mpr hu.pos
  have he : c^2 = area U := Real.sq_sqrt hu.pos.le
  have ha : area (c • square 1) = area U := by
    rw [area_scale hc,he,unit_square.unit,mul_one]
  apply h _ (unit_square.toBody.scale hc) ha
  intro i hi hin
  apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
  rw [S.scale unit_square.toBody hc hi,he,← S.value_normal hu hi]
  have hr := (core.exhaustion (normal_unit hu).toBody).ratio hi hin
  rw [← S.value_normal hu hn] at hlarge
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (sine.reference hi).trans_le
  apply le_of_mul_le_mul_left _ hn'
  linarith only [hr,mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α := ℝ) i)]

end FlatContainers.Plane.Spectrum
