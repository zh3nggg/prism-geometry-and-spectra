import Gpt.FlatDomainMinimal
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant

/-!
Rotation of a chord into the first coordinate in the Euclidean metric.
The product type carries its standard topology. We use the Euclidean
length explicitly, rather than the sup metric of the product instance.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set
open scoped ENNReal Pointwise

variable {U : Region} {P c s : ℝ} {x y : Point}

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def chord (x y : Point) := Real.sqrt ((x.1-y.1)^2+(x.2-y.2)^2)

def diameter (U : Region) := sSup {d : ℝ | ∃ x ∈ U, ∃ y ∈ U, chord x y = d}

def rot (c s : ℝ) : Point →ₗ[ℝ] Point :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![c, s; -s, c]

lemma det_rot (h : c^2+s^2 = 1) : LinearMap.det (rot c s) = 1 := by
  rw [rot,LinearMap.det_toLin,Matrix.det_fin_two]
  simp
  linarith only [h]

lemma area_rot (h : c^2+s^2 = 1) (U : Region) :
    volume (rot c s '' U) = volume U := by
  rw [Measure.addHaar_image_linearMap volume,det_rot h]
  simp

lemma UnitArea.rotate (hu : UnitArea U) (h : c^2+s^2 = 1) :
    UnitArea (rot c s '' U) := by
  have hn : LinearMap.det (rot c s) ≠ 0 := (det_rot h).symm ▸ one_ne_zero
  have ho : IsOpen (rot c s '' U) :=
    ((rot c s).equivOfDetNeZero hn).toContinuousLinearEquiv.isOpenMap _ hu.opens
  refine ⟨⟨⟨ho,by rw [area_rot h]; exact hu.finite⟩,hu.inhabited.image _⟩,?_⟩
  simpa only [area,measureReal_def,area_rot h] using hu.unit

lemma align (hp : 0 < chord x y) :
    ∃ c s, c^2+s^2 = 1 ∧ (rot c s x).1 - (rot c s y).1 = chord x y := by
  have he : chord x y ^ 2 = (x.1-y.1)^2+(x.2-y.2)^2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨(x.1-y.1)/chord x y,(x.2-y.2)/chord x y,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,← he,div_self (by positivity)]
  · simp only [rot,Matrix.toLin_finTwoProd_apply]
    field_simp
    linarith only [he]

lemma Gap.length (h : Gap U false P) (hp : 0 < P) (hu : IsPreconnected U)
    (hx : x ∈ U) (hy : y ∈ U) : x.1-y.1 ≤ P := by
  by_contra! hwide
  obtain ⟨l,hl⟩ := h
  let i := ⌊(y.1-l)/P⌋
  have ha := (le_div_iff₀ hp).mp (show (i:ℝ) ≤ (y.1-l)/P from Int.floor_le _)
  have hb := (div_lt_iff₀ hp).mp (show (y.1-l)/P < (i:ℝ)+1 from Int.lt_floor_add_one _)
  have hi : l+((i+1:ℤ):ℝ)*P ∈ Icc y.1 x.1 := by
    push_cast
    exact ⟨by linarith only [hb],by linarith only [ha,hwide]⟩
  obtain ⟨z,hz,he⟩ := hu.intermediate_value hy hx continuous_fst.continuousOn hi
  exact hl z hz (i+1) he

def Spectrum.Isotropic (S : Spectrum) :=
  ∀ c s, c^2+s^2 = 1 → ∀ {U : Region}, UnitArea U → ∀ i, 1 ≤ i →
    S.value (rot c s '' U) i = S.value U i

end FlatContainers.Plane
