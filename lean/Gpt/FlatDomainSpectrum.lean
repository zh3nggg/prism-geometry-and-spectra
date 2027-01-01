import Gpt.FlatDomainPlane

/-!
Scalar spectral input for bounded or unbounded open sets of finite area.
The inclusive counting function handles arbitrary multiplicities.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set
open scoped ENNReal Pointwise

variable {U V X Y : Region} {t s : ℝ} {j n : ℕ}

structure Spectrum where
  value : Region → ℕ → ℝ
  count : Region → ℝ → ℕ
  counts : ∀ {U j t}, Body U → 1 ≤ j → (j ≤ count U t ↔ value U j ≤ t)
  empty : ∀ t, count ∅ t = 0
  fk : ∀ {U}, Body U → 18 ≤ area U * value U 1
  translate : ∀ {U} (v : Point) {j}, Body U → 1 ≤ j → value (v +ᵥ U) j = value U j
  scale : ∀ {U s j}, Body U → 0 < s → 1 ≤ j → s^2*value (s • U) j = value U j
  add : ∀ {U V}, Regular U → Regular V → Disjoint U V →
    ∀ t, count (U ∪ V) t = count U t + count V t
  sum : ∀ (L : ℤ → Region), Regular (⋃ i, L i) → (∀ i, IsOpen (L i)) →
    Pairwise (fun i j => Disjoint (L i) (L j)) →
    ∀ t, count (⋃ i, L i) t = ∑' i, count (L i) t

namespace Spectrum
variable (S : Spectrum)

def LE (n : ℕ) (X Y : Region) := ∀ j, 1 ≤ j → j ≤ n → S.value X j ≤ S.value Y j

lemma LE.refl (X : Region) : S.LE n X X := fun _ _ _ => le_rfl

lemma LE.trans {S : Spectrum} (h : S.LE n X Y) (h' : S.LE n Y V) : S.LE n X V :=
  fun i hi hi' => (h i hi hi').trans (h' i hi hi')

lemma lower (h : UnitArea U) : 18 ≤ S.value U 1 := by
  simpa only [h.unit,one_mul] using S.fk h.toBody

lemma mono (h : Body U) (hj : 1 ≤ j) (hn : j ≤ n) : S.value U j ≤ S.value U n := by
  have hc := (S.counts (j := n) (t := S.value U n) h (hj.trans hn)).mpr le_rfl
  exact (S.counts h hj).mp (hn.trans hc)

lemma count_mono (h : Regular U) (ht : t ≤ s) : S.count U t ≤ S.count U s := by
  rcases U.eq_empty_or_nonempty with hu|hu
  · rw [hu,S.empty,S.empty]
  let hb : Body U := ⟨h,hu⟩
  rcases Nat.eq_zero_or_pos (S.count U t) with hz|hz
  · rw [hz]; exact Nat.zero_le _
  exact (S.counts hb hz).mpr (((S.counts hb hz).mp le_rfl).trans ht)

lemma positive (h : Body U) (hj : 1 ≤ j) : 0 < S.value U j :=
  lt_of_lt_of_le (pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (S.fk h)) h.pos.le)
    (S.mono h le_rfl hj)

lemma value_normal (h : Body U) (hj : 1 ≤ j) :
    S.value (normal U) j = area U * S.value U j := by
  have hh := S.scale h (scale_normal h) hj
  rw [inv_pow,Real.sq_sqrt h.pos.le] at hh
  rw [← div_eq_inv_mul] at hh
  exact ((div_eq_iff h.pos.ne').mp hh).trans (mul_comm _ _)

lemma normalize_le (h : Body U) (h' : Body V) (hs : area U ≤ area V)
    (he : S.LE n U V) : S.LE n (normal U) (normal V) := by
  intro i hi hin
  rw [S.value_normal h hi,S.value_normal h' hi]
  exact mul_le_mul hs (he i hi hin) (S.positive h hi).le h'.pos.le

lemma scale_le (hu : Body U) (hv : Body V) (hs : 0 < s) (h : S.LE n U V) :
    S.LE n (s • U) (s • V) := by
  intro i hi hin
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  rw [S.scale hu hs hi,S.scale hv hs hi]
  exact h i hi hin

lemma direct (hu : Regular U) (hv : Regular V) (hd : Disjoint U V)
    (he : Y = U ∪ V) (hy : Body Y) (hj : 1 ≤ j) :
    j ≤ S.count U (S.value Y j) + S.count V (S.value Y j) := by
  rw [← S.add hu hv hd,← he]
  exact (S.counts hy hj).mpr le_rfl

lemma body_of_count (hu : Regular U) (hj : 1 ≤ S.count U t) : Body U := by
  refine ⟨hu,Set.ne_empty_iff_nonempty.mp ?_⟩
  intro he
  rw [he,S.empty] at hj
  omega

end Spectrum
end FlatContainers.Plane
