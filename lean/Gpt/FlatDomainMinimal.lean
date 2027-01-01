import Gpt.FlatDomainPhysical

/-!
Minimality with respect to strict simultaneous improvement. Every
separated part must resist any replacement that uses less area and
preserves the counting function up to the terminal eigenvalue.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set
open scoped ENNReal Pointwise

variable {U V X Y Z : Region} {n i : ℕ} {L : ℝ}

structure Shelf (U : Region) : Prop extends Regular U where
  fits : ∃ b, 0 < b ∧ U ⊆ square b

lemma empty_regular : Regular ∅ := ⟨isOpen_empty,by simp⟩

lemma empty_area : area ∅ = 0 := by simp [area]

lemma empty_shelf : Shelf ∅ := ⟨empty_regular,1,zero_lt_one,empty_subset _⟩

lemma Regular.translate (h : Regular U) (v : Point) : Regular (v +ᵥ U) :=
  ⟨h.opens.vadd v,by
    rcases U.eq_empty_or_nonempty with he|he
    · simp [he]
    · exact ((show Body U from ⟨h,he⟩).translate v).finite⟩

namespace Spectrum
variable (S : Spectrum)

def Minimal (n : ℕ) (U : Region) : Prop :=
  ∀ V, Body V → area V = area U →
    ¬∀ i, 1 ≤ i → i ≤ n → S.value V i < S.value U i

def Covers (L : ℝ) (U V : Region) : Prop := ∀ t ≤ L, S.count U t ≤ S.count V t

variable {S}

lemma Minimal.area_le (h : S.Minimal n U) (hu : Body U) (hv : Body V)
    (hl : S.LE n V U) : area U ≤ area V := by
  by_contra! hh
  let c := Real.sqrt (area U / area V)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hu.pos hv.pos)
  have he : c^2 = area U / area V := Real.sq_sqrt (div_pos hu.pos hv.pos).le
  have hc' : 1 < c^2 := by rw [he]; exact (one_lt_div hv.pos).mpr hh
  have ha : area (c • V) = area U := by
    rw [area_scale hc,he,div_mul_cancel₀ _ hv.pos.ne']
  apply h _ (hv.scale hc) ha
  intro i hi hin
  apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
  rw [S.scale hv hc hi]
  exact (hl i hi hin).trans_lt (lt_mul_of_one_lt_left (S.positive hu hi) hc')

lemma Covers.trans (h : S.Covers L U V) (h' : S.Covers L V X) : S.Covers L U X :=
  fun _ ht => (h _ ht).trans (h' _ ht)

lemma Covers.translate (h : S.Covers L U V) (hv : Regular V) (v : Point) :
    S.Covers L U (v +ᵥ V) := by
  intro t ht
  rcases Nat.eq_zero_or_pos (S.count V t) with hz|hz
  · exact (h t ht).trans (hz.le.trans (Nat.zero_le _))
  have hb := S.body_of_count hv hz
  refine (h t ht).trans ((S.counts (hb.translate v) hz).mpr ?_)
  rw [S.translate v hb hz]
  exact (S.counts hb hz).mp le_rfl

lemma LE.covers (h : S.LE (S.count U L) V U) (hu : Body U) (hv : Body V) :
    S.Covers L U V := by
  intro t ht
  rcases Nat.eq_zero_or_pos (S.count U t) with hz|hz
  · exact hz.le.trans (Nat.zero_le _)
  exact (S.counts hv hz).mpr
    ((h _ hz (S.count_mono hu.toRegular ht)).trans ((S.counts hu hz).mp le_rfl))

lemma vacant (S : Spectrum) (hu : Regular U) (h : S.count U L = 0) : S.Covers L U ∅ :=
  fun _ ht => (S.count_mono hu ht).trans (h.le.trans (Nat.zero_le _))

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma shelve (data : S.Inputs H K) (hu : Regular U) (L : ℝ) :
    ∃ V, Shelf V ∧ area V ≤ area U ∧ S.Covers L U V := by
  rcases Nat.eq_zero_or_pos (S.count U L) with hz|hz
  · exact ⟨∅,empty_shelf,empty_area.le.trans measureReal_nonneg,S.vacant hu hz⟩
  have hb := S.body_of_count hu hz
  have he := (S.counts hb hz).mp le_rfl
  have hl := (S.positive hb hz).trans_le he
  obtain ⟨V,hv,hv',hs,hle⟩ := physical_window data hb hz
    (mul_le_mul_of_nonneg_left he hb.pos.le)
  have ha := hb.pos
  exact ⟨V,⟨hv.toRegular,_,by positivity,hs⟩,hv'.le,hle.covers hb hv⟩

lemma Minimal.part (h : S.Minimal n U) (data : S.Inputs H K)
    (hu : Body U) (hn : 1 ≤ n) (hx : Regular X) (hy : Regular Y)
    (hd : Disjoint X Y) (he : U = X ∪ Y)
    (hv : Regular V) (hc : S.Covers (S.value U n) X V) : area X ≤ area V := by
  obtain ⟨A,hA,hva,hca⟩ := shelve data hv (S.value U n)
  obtain ⟨B,hB,hvb,hcb⟩ := shelve data hy (S.value U n)
  obtain ⟨r,hr,hr'⟩ := hA.fits
  obtain ⟨s,hs,hs'⟩ := hB.fits
  let v : Point := (r,0)
  have hdis : Disjoint A (v +ᵥ B) := (stack hr' hs' hr hs).1
  have hb' := hB.toRegular.translate v
  let W := A ∪ (v +ᵥ B)
  have hw : Regular W := hA.toRegular.union hb'
  have hj (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : i ≤ S.count W (S.value U i) := by
    have ht := S.mono hu hi hin
    rw [show W = A ∪ (v +ᵥ B) from rfl,S.add hA.toRegular hb' hdis]
    exact (S.direct hx hy hd he hu hi).trans (Nat.add_le_add
      ((hc.trans hca) _ ht) (hcb.translate hB.toRegular v _ ht))
  have hw' := S.body_of_count hw (hj 1 le_rfl hn)
  have hwa := h.area_le hu hw' (fun i hi hin => (S.counts hw' hi).mp (hj i hi hin))
  change area U ≤ area (A ∪ (v +ᵥ B)) at hwa
  rw [he,area_add hx hy hd,area_add hA.toRegular hb' hdis,area_translate] at hwa
  linarith only [hwa,hva,hvb]

lemma Minimal.active (h : S.Minimal n U) (data : S.Inputs H K)
    (hu : Body U) (hn : 1 ≤ n) (hx : Body X) (hy : Regular Y)
    (hd : Disjoint X Y) (he : U = X ∪ Y) : 1 ≤ S.count X (S.value U n) := by
  rcases Nat.eq_zero_or_pos (S.count X (S.value U n)) with hz|hz
  · have hh := h.part data hu hn hx.toRegular hy hd he empty_regular (S.vacant hx.toRegular hz)
    exact (hx.pos.not_ge (hh.trans empty_area.le)).elim
  exact hz

end Spectrum
end FlatContainers.Plane
