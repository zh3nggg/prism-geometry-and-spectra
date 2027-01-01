import Gpt.FlatDomainLineArc
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Gpt.FlatDomainSobPlane
import Gpt.FlatDomainBands
import Mathlib.MeasureTheory.Integral.Prod

/-!
Sharp Poincaré inequality on a real open set, with the length of the
entire set in the denominator. The cotangent times the local mass
is a compactly supported flux, which integrates to zero after
differentiation. The argument works with complex-valued functions.
-/
noncomputable section
namespace FlatContainers.Line
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {V : Set ℝ} {a b x : ℝ} {f : ℝ → ℂ}

def slope (V : Set ℝ) (x : ℝ) :=
  rate V * Real.cos (angle V x) / Real.sin (angle V x)

def flux (V : Set ℝ) (f : ℝ → ℂ) (x : ℝ) := slope V x * ‖f x‖^2

lemma riccati (ho : IsOpen V) (hv : volume V ≠ ⊤) (hx : x ∈ V) :
    HasDerivAt (slope V) (-(rate V)^2 - slope V x^2) x := by
  have ha : HasDerivAt (angle V) (rate V) x := by
    have hh := (arc_deriv ho hv hx).const_mul (rate V)
    rw [mul_one] at hh
    exact hh
  have hn := (positive ho hv hx).ne'
  convert (ha.cos.const_mul (rate V)).div ha.sin hn using 1
  · funext t
    rfl
  · unfold slope
    field_simp

lemma flux_smooth (ho : IsOpen V) (hv : volume V ≠ ⊤)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ V) :
    ContDiff ℝ ∞ (flux V f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · have ha : ContDiffAt ℝ ∞ (angle V) x :=
      contDiffAt_const.mul (arc_diffable ho hv (hs hx))
    exact ((contDiffAt_const.mul ha.cos).div ha.sin (positive ho hv (hs hx)).ne').mul
      (hf.norm_sq ℂ).contDiffAt
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    simp [flux,image_eq_zero_of_notMem_tsupport hy]

lemma flux_compact (V : Set ℝ) (hc : HasCompactSupport f) :
    HasCompactSupport (flux V f) := by
  refine HasCompactSupport.intro hc ?_
  intro x hx
  simp [flux,image_eq_zero_of_notMem_tsupport hx]

lemma point (ho : IsOpen V) (hv : volume V ≠ ⊤)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ V) (x : ℝ) :
    deriv (flux V f) x ≤ ‖deriv f x‖^2 - (rate V)^2 * ‖f x‖^2 := by
  by_cases hx : x ∈ tsupport f
  · have hh := (riccati ho hv (hs hx)).mul
      ((hf.differentiable (by simp) x).hasDerivAt.norm_sq)
    have he : deriv (flux V f) x = _ := hh.deriv
    rw [he]
    have hn := sq_nonneg ‖slope V x • f x - deriv f x‖
    rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hn
    linarith
  · have hh : flux V f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      simp [flux,image_eq_zero_of_notMem_tsupport hy]
    rw [hh.deriv_eq,deriv_const,image_eq_zero_of_notMem_tsupport hx]
    simp

lemma flux_total (ho : IsOpen V) (hv : volume V ≠ ⊤)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ V) :
    (∫ x, deriv (flux V f) x) = 0 := by
  have hd : ContDiff ℝ 1 (flux V f) := (flux_smooth ho hv hf hs).of_le (by simp)
  have hk := flux_compact V hc
  have hi : Integrable (deriv (flux V f)) := (hd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hk.deriv
  rw [← integral_add_compl (measurableSet_Iic (a:= (0:ℝ))) hi,compl_Iic,
    hk.integral_Iic_deriv_eq hd,hk.integral_Ioi_deriv_eq hd,add_neg_cancel]

theorem poincare (ho : IsOpen V) (hv : volume V ≠ ⊤)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ V) :
    (rate V)^2 * (∫ x, ‖f x‖^2) ≤ ∫ x, ‖deriv f x‖^2 := by
  have hi : Integrable (fun x => ‖f x‖^2) := by
    simp_rw [sq]
    exact (hf.continuous.norm.mul hf.continuous.norm).integrable_of_hasCompactSupport
      hc.norm.mul_right
  have hg : Integrable (fun x => ‖deriv f x‖^2) := by
    have hh := (hf.continuous_deriv (by simp)).norm
    simp_rw [sq]
    exact (hh.mul hh).integrable_of_hasCompactSupport hc.deriv.norm.mul_right
  have hd : Integrable (deriv (flux V f)) := ((flux_smooth ho hv hf hs).continuous_deriv (by simp)).integrable_of_hasCompactSupport
    (flux_compact V hc).deriv
  have hh := integral_mono hd (hg.sub (hi.const_mul ((rate V)^2))) (point ho hv hf hs)
  simp only [Pi.sub_apply] at hh
  rw [flux_total ho hv hf hc hs,integral_sub hg (hi.const_mul _),integral_const_mul] at hh
  exact sub_nonneg.mp hh

end FlatContainers.Line
#print axioms FlatContainers.Line.riccati
#print axioms FlatContainers.Line.poincare
end


/-!
Coordinate slices in both orientations. A smooth compactly supported
test restricts to a smooth compactly supported test on every open
slice, including the empty slice.
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder
open MeasureTheory Set Filter Metric Sob Dirichlet
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {U : Region} {a : Bool} {P x y : ℝ} {w : Point → ℂ}

def index (a : Bool) : Fin 2 := if a then 0 else 1

def insert (a : Bool) (x y : ℝ) : Point := if a then (y,x) else (x,y)

def fibre (U : Region) (a : Bool) (x : ℝ) := insert a x ⁻¹' U

def width (U : Region) (a : Bool) (x : ℝ) := volume (fibre U a x)

@[simp] lemma coord_insert (a : Bool) (x y : ℝ) : coord a (insert a x y) = x := by
  cases a <;> rfl

@[simp] lemma other_insert (a : Bool) (x y : ℝ) : coord (!a) (insert a x y) = y := by
  cases a <;> rfl

@[simp] lemma insert_coord (a : Bool) (z : Point) :
    insert a (coord a z) (coord (!a) z) = z := by
  cases a <;> rfl

lemma view_smooth (a : Bool) (x : ℝ) : ContDiff ℝ ∞ (insert a x) := by
  cases a
  · exact contDiff_const.prodMk contDiff_id
  · exact contDiff_id.prodMk contDiff_const

lemma project (a : Bool) : QuasiMeasurePreserving (coord a) volume volume := by
  cases a
  · exact Measure.quasiMeasurePreserving_fst
  · exact Measure.quasiMeasurePreserving_snd

lemma coord_lip (a : Bool) : LipschitzWith 1 (coord a) := by
  cases a
  · exact LipschitzWith.prod_fst
  · exact LipschitzWith.prod_snd

lemma width_meas (hu : IsOpen U) (a : Bool) : Measurable (width U a) := by
  cases a
  · exact measurable_measure_prodMk_left hu.measurableSet
  · exact measurable_measure_prodMk_right hu.measurableSet

lemma width_total (hu : IsOpen U) (a : Bool) : (∫⁻ x, width U a x) = volume U := by
  cases a
  · exact (Measure.prod_apply hu.measurableSet).symm
  · exact (Measure.prod_apply_symm hu.measurableSet).symm

lemma width_finite (hu : Body U) (a : Bool) : ∀ᵐ x ∂volume, width U a x ≠ ⊤ := by
  exact ae_lt_top (width_meas hu.opens a) ((width_total hu.opens a).trans_ne hu.finite)
    |>.mono fun _ h => h.ne

lemma fibre_open (hu : IsOpen U) (a : Bool) (x : ℝ) : IsOpen (fibre U a x) :=
  hu.preimage (view_smooth a x).continuous

lemma view_compact (hw : HasCompactSupport w) (a : Bool) (x : ℝ) :
    HasCompactSupport (w ∘ insert a x) := by
  have hk : IsCompact (tsupport w) := hw
  refine HasCompactSupport.intro (hk.image (coord_lip (!a)).continuous) ?_
  intro y hy
  change w (insert a x y) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hy ⟨_,h,other_insert a x y⟩)

lemma view_support (hs : tsupport w ⊆ U) (a : Bool) (x : ℝ) :
    tsupport (w ∘ insert a x) ⊆ fibre U a x := by
  have hh : tsupport (w ∘ insert a x) ⊆ insert a x ⁻¹' tsupport w := by
    refine closure_minimal ?_ ((isClosed_tsupport w).preimage (view_smooth a x).continuous)
    exact fun y hy => subset_tsupport w hy
  exact hh.trans (preimage_mono hs)

lemma insert_shift (a : Bool) (x y t : ℝ) :
    insert a x (y+t) = insert a x y + t • axes (index a) := by
  cases a <;> simp [insert,axes,index,Prod.smul_mk,Prod.mk_add_mk]

lemma view_deriv (hw : ContDiff ℝ ∞ w) (a : Bool) (x y : ℝ) :
    deriv (w ∘ insert a x) y = D (axes (index a)) w (insert a x y) := by
  have hf := ((hw.comp (view_smooth a x)).differentiable (by simp) y).hasDerivAt
  have hh := hf.scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add y) (by simp)
  have he : (w ∘ insert a x) ∘ (fun t : ℝ => y+t) =
      fun t => w (insert a x y + t • axes (index a)) := by
    funext t
    simp [insert_shift]
  rw [he,one_smul] at hh
  exact hh.unique (((hw.differentiable (by simp) _).hasFDerivAt).hasLineDerivAt _)

theorem slice_bound (hu : IsOpen U) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ U) (hx : width U a x ≠ ⊤) :
    (Real.pi / (width U a x).toReal)^2 * (∫ y, ‖w (insert a x y)‖^2) ≤
      ∫ y, ‖D (axes (index a)) w (insert a x y)‖^2 := by
  have h := Line.poincare (fibre_open hu a x) hx (hw.comp (view_smooth a x))
    (view_compact hc a x) (view_support hs a x)
  simp_rw [view_deriv hw] at h
  exact h

end FlatContainers.Plane.Cylinder
#print axioms FlatContainers.Plane.Cylinder.slice_bound
end
