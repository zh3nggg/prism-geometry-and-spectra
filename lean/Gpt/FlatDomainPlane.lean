import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Open plane sets, their actual Lebesgue areas and the elementary geometry
of normalizing, translating and fitting them into an open square.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set
open scoped ENNReal Pointwise

abbrev Point := ℝ × ℝ
abbrev Region := Set Point

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def area (U : Region) := volume.real U

structure Regular (U : Region) : Prop where
  opens : IsOpen U
  finite : volume U ≠ ∞

structure Body (U : Region) : Prop extends Regular U where
  inhabited : U.Nonempty

structure UnitArea (U : Region) : Prop extends Body U where
  unit : area U = 1

variable {U V : Region} {s r b : ℝ} {a : Bool}

lemma Regular.subset (h : Regular U) (hv : V ⊆ U) (ho : IsOpen V) : Regular V :=
  ⟨ho,measure_ne_top_of_subset hv h.finite⟩

lemma Body.pos (h : Body U) : 0 < area U :=
  ENNReal.toReal_pos (h.opens.measure_pos volume h.inhabited).ne' h.finite

lemma Regular.union (h : Regular U) (hv : Regular V) : Regular (U ∪ V) :=
  ⟨h.opens.union hv.opens,measure_union_ne_top h.finite hv.finite⟩

lemma Body.union (h : Body U) (hv : Body V) : Body (U ∪ V) :=
  ⟨h.toRegular.union hv.toRegular,h.inhabited.mono subset_union_left⟩

lemma area_add (h : Regular U) (hv : Regular V) (hd : Disjoint U V) :
    area (U ∪ V) = area U + area V :=
  measureReal_union hd hv.opens.measurableSet h.finite hv.finite

lemma area_mono (hv : Regular V) (h : U ⊆ V) : area U ≤ area V :=
  measureReal_mono h hv.finite

lemma volume_scale (hs : 0 < s) (U : Region) :
    volume (s • U) = ENNReal.ofReal (s^2) * volume U := by
  rw [Measure.addHaar_smul_of_nonneg volume hs.le]
  simp [Point,Module.finrank_prod]

lemma area_scale (hs : 0 < s) (U : Region) : area (s • U) = s^2*area U := by
  simp only [area,measureReal_def]
  rw [volume_scale hs,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]

lemma Body.scale (h : Body U) (hs : 0 < s) : Body (s • U) := by
  refine ⟨⟨h.opens.smul₀ hs.ne',?_⟩,h.inhabited.image _⟩
  rw [volume_scale hs]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.finite

lemma Body.translate (h : Body U) (v : Point) : Body (v +ᵥ U) :=
  ⟨⟨h.opens.vadd v,by rw [measure_vadd]; exact h.finite⟩,h.inhabited.image _⟩

lemma area_translate (v : Point) (U : Region) : area (v +ᵥ U) = area U := by
  simp only [area,measureReal_def]
  rw [measure_vadd]

lemma UnitArea.translate (h : UnitArea U) (v : Point) : UnitArea (v +ᵥ U) :=
  ⟨h.toBody.translate v,(area_translate v _).trans h.unit⟩

def normal (U : Region) := (Real.sqrt (area U))⁻¹ • U

lemma scale_normal (h : Body U) : 0 < (Real.sqrt (area U))⁻¹ :=
  inv_pos.mpr (Real.sqrt_pos.mpr h.pos)

lemma normal_unit (h : Body U) : UnitArea (normal U) := by
  refine ⟨h.scale (scale_normal h),?_⟩
  rw [normal,area_scale (scale_normal h),inv_pow,Real.sq_sqrt h.pos.le,inv_mul_cancel₀ h.pos.ne']

def coord (a : Bool) (x : Point) := if a then x.2 else x.1

def Thin (U : Region) (a : Bool) (b : ℝ) :=
  ∃ l : ℝ, ∀ x ∈ U, l < coord a x ∧ coord a x < l + b

def square (b : ℝ) : Region := Ioo 0 b ×ˢ Ioo 0 b

lemma Thin.mono (h : Thin U a b) (hu : V ⊆ U) (hb : b ≤ r) : Thin V a r := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,fun x hx => ⟨(hl x (hu hx)).1,(hl x (hu hx)).2.trans_le (by gcongr)⟩⟩

lemma Thin.scale (h : Thin U a b) (hs : 0 < s) : Thin (s • U) a (s*b) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨s*l,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have he : coord a (s • x) = s*coord a x := by cases a <;> rfl
  change s*l < coord a (s • x) ∧ coord a (s • x) < _
  rw [he,← mul_add]
  exact ⟨mul_lt_mul_of_pos_left (hl x hx).1 hs,mul_lt_mul_of_pos_left (hl x hx).2 hs⟩

lemma Thin.normal (h : Thin U a b) (hu : Body U) :
    Thin (normal U) a (b/Real.sqrt (area U)) := by
  rw [div_eq_inv_mul]
  exact h.scale (scale_normal hu)

lemma fit (h₁ : Thin U false b) (h₂ : Thin U true b) : ∃ v : Point, v +ᵥ U ⊆ square b := by
  obtain ⟨s,hx⟩ := h₁
  obtain ⟨t,hy⟩ := h₂
  refine ⟨(-s,-t),?_⟩
  rintro _ ⟨x,h,rfl⟩
  have ha : s < x.1 ∧ x.1 < s+b := hx x h
  have hb : t < x.2 ∧ x.2 < t+b := hy x h
  change (-s + x.1 ∈ Ioo 0 b) ∧ (-t + x.2 ∈ Ioo 0 b)
  simp only [mem_Ioo]
  constructor <;> constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

lemma scale_square (h : U ⊆ square b) (hs : 0 < s) : s • U ⊆ square (s*b) := by
  rintro _ ⟨x,hx,rfl⟩
  have hh := h hx
  exact ⟨⟨mul_pos hs hh.1.1,mul_lt_mul_of_pos_left hh.1.2 hs⟩,
    ⟨mul_pos hs hh.2.1,mul_lt_mul_of_pos_left hh.2.2 hs⟩⟩

lemma stack (hu : U ⊆ square b) (hv : V ⊆ square s) (hb : 0 < b) (hs : 0 < s) :
    Disjoint U ((b,(0:ℝ)) +ᵥ V) ∧ U ∪ ((b,(0:ℝ)) +ᵥ V) ⊆ square (b+s) := by
  constructor
  · apply disjoint_left.mpr
    rintro _ h ⟨x,hx,rfl⟩
    have hh : b+x.1 < b := (hu h).1.2
    linarith only [hh,(hv hx).1.1]
  · apply union_subset
    · exact hu.trans (Set.prod_mono (Ioo_subset_Ioo le_rfl (le_add_of_nonneg_right hs.le))
        (Ioo_subset_Ioo le_rfl (le_add_of_nonneg_right hs.le)))
    · rintro _ ⟨x,hx,rfl⟩
      have hh := hv hx
      change b+x.1 ∈ Ioo 0 (b+s) ∧ 0+x.2 ∈ Ioo 0 (b+s)
      simp only [mem_Ioo,zero_add]
      exact ⟨⟨add_pos hb hh.1.1,by linarith only [hh.1.2]⟩,
        ⟨hh.2.1,by linarith only [hh.2.2,hb]⟩⟩

end FlatContainers.Plane
