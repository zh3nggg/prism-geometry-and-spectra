import Gpt.FlatDomainMultiEntry

/-!
Area-preserving diagonal stretch of the complex closed gradient
graph. Each coordinate picks up the inverse of its length scale.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.TwoShapes
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n k d : ℕ} {a t E : ℝ}

def stretch (t : ℝ) : Point →ₗ[ℝ] Point :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![t,0;0,t⁻¹]

def rectangle (t : ℝ) := stretch t '' square 1

lemma determinant (h : 0 < t) : LinearMap.det (stretch t) = 1 := by
  rw [stretch,LinearMap.det_toLin,Matrix.det_fin_two]
  simp [h.ne']

lemma area_image (h : 0 < t) (U : Region) : volume (stretch t '' U) = volume U := by
  rw [Measure.addHaar_image_linearMap volume,determinant h]
  simp

lemma unit (h : 0 < t) : UnitArea (rectangle t) := by
  have hn : LinearMap.det (stretch t) ≠ 0 := (determinant h).symm ▸ one_ne_zero
  have ho : IsOpen (rectangle t) :=
    ((stretch t).equivOfDetNeZero hn).toContinuousLinearEquiv.isOpenMap _ unit_square.opens
  have he : volume (rectangle t) = 1 := (area_image h _).trans volume_square
  exact ⟨⟨⟨ho,by rw [he]; norm_num⟩,unit_square.inhabited.image _⟩,
    by simp [area,measureReal_def,he]⟩

lemma inverse (h : 0 < t) (z : Point) : stretch t (stretch t⁻¹ z) = z := by
  ext <;> simp [stretch,Matrix.toLin_finTwoProd_apply,← mul_assoc,h.ne']

lemma reverse (h : 0 < t) (z : Point) : stretch t⁻¹ (stretch t z) = z := by
  simpa only [inv_inv] using inverse (inv_pos.mpr h) z

lemma measured (h : 0 < t) : MeasurePreserving (stretch t⁻¹) volume volume := by
  have hm := (stretch t⁻¹).continuous_of_finiteDimensional.measurable
  refine ⟨hm,Measure.ext fun U hU => ?_⟩
  have he : (stretch t⁻¹) ⁻¹' U = stretch t '' U := by
    ext z
    constructor
    · exact fun hz => ⟨_,hz,inverse h z⟩
    · rintro ⟨x,hx,rfl⟩
      exact show stretch t⁻¹ (stretch t x) ∈ U by rwa [reverse h]
  rw [Measure.map_apply hm hU,he,area_image h]

def pull (h : 0 < t) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (stretch t⁻¹) (measured h)

lemma pull_ae (h : 0 < t) (u : H) :
    ⇑(pull h u) =ᵐ[volume] u ∘ stretch t⁻¹ :=
  Lp.coeFn_compMeasurePreserving u (measured h)

def factor (t : ℝ) (k : Fin 2) : ℝ := if k = 0 then t⁻¹ else t

lemma axis (t : ℝ) (k : Fin 2) : stretch t⁻¹ (axes k) = factor t k • axes k := by
  fin_cases k <;> simp [stretch,Matrix.toLin_finTwoProd_apply,axes,factor]

def chain (h : 0 < t) (v : K) : K :=
  WithLp.toLp 2 (fun i => factor t i • pull h (v i))

def both (h : 0 < t) (z : H × K) := (pull h z.1,chain h z.2)

lemma both_cont (h : 0 < t) : Continuous (both h) := by
  refine ((pull h).continuous.comp continuous_fst).prodMk ?_
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi ?_))
  intro i
  have hv : Continuous (fun z : H × K => z.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => H) i).comp continuous_snd
  exact (show Continuous (fun _ : H × K => factor t i) from continuous_const).smul
    ((pull h).continuous.comp hv)

lemma support (h : 0 < t) {f : Point → ℂ} (hs : tsupport f ⊆ U) :
    tsupport (f ∘ stretch t⁻¹) ⊆ stretch t '' U := by
  have hu : tsupport (f ∘ stretch t⁻¹) ⊆ (stretch t⁻¹) ⁻¹' tsupport f :=
    closure_minimal (fun _ hz => subset_closure hz)
      ((isClosed_tsupport f).preimage (stretch t⁻¹).continuous_of_finiteDimensional)
  exact fun z hz => ⟨_,hs (hu hz),inverse h z⟩

lemma partials {f : Point → ℂ} (hf : ContDiff ℝ ∞ f) (z : Point) (i : Fin 2) :
    D (axes i) (f ∘ stretch t⁻¹) z = factor t i • D (axes i) f (stretch t⁻¹ z) := by
  let T := (stretch t⁻¹).toContinuousLinearMap
  have ht : HasFDerivAt (stretch t⁻¹) T z := T.hasFDerivAt
  have he : T (axes i) = factor t i • axes i := axis t i
  rw [D,D,fderiv_comp _ (hf.differentiable (by simp) _) ht.differentiableAt,
    ht.fderiv,ContinuousLinearMap.comp_apply,he,map_smul]

lemma tests (h : 0 < t) {z : H × K} (hz : z ∈ test ℂ volume axes U) :
    both h z ∈ test ℂ volume axes (stretch t '' U) := by
  obtain ⟨f,hf,hc,hs,he,hg⟩ := hz
  have ht : ContDiff ℝ ∞ (stretch t⁻¹) := (stretch t⁻¹).toContinuousLinearMap.contDiff
  have hk : HasCompactSupport (f ∘ stretch t⁻¹) :=
    (hc.image (stretch t).continuous_of_finiteDimensional).of_isClosed_subset
      (isClosed_tsupport _) (support h Subset.rfl)
  refine ⟨_,hf.comp ht,hk,support h hs,?_,?_⟩
  · exact (pull_ae h z.1).trans ((measured h).quasiMeasurePreserving.ae he)
  · intro i
    change ⇑(factor t i • pull h (z.2 i)) =ᵐ[volume] _
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [pull_ae h (z.2 i),(measured h).quasiMeasurePreserving.ae (hg i)] with x hx hx'
    rw [Pi.smul_apply,hx,Function.comp_apply,hx',partials hf]

lemma graphs (h : 0 < t) {z : H × K} (hz : z ∈ graph ℂ volume axes U) :
    both h z ∈ graph ℂ volume axes (stretch t '' U) := by
  have hc : IsClosed (graph ℂ volume axes (stretch t '' U) : Set (H × K)) :=
    (test ℂ volume axes (stretch t '' U)).isClosed_topologicalClosure
  exact closure_minimal (t := both h ⁻¹' (graph ℂ volume axes (stretch t '' U) : Set (H × K)))
    (s := (test ℂ volume axes U : Set (H × K))) (fun _ hp => test_le (tests h hp))
    (hc.preimage (both_cont h)) hz

def transport (h : 0 < t) : Domain (square 1) →ₗ[ℂ] Domain (rectangle t) :=
  ((pull h).toLinearMap.comp (Domain (square 1)).subtype).codRestrict _
    (fun u => dom_iff.mpr ⟨_,graphs h (grad_mem u)⟩)

lemma norm (h : 0 < t) (u : Domain (square 1)) :
    ‖transport h u‖ = ‖u‖ := (pull h).norm_map _

lemma derivative (h : 0 < t) (u : Domain (square 1)) :
    ‖G (rectangle t) (transport h u)‖^2 =
      (t^2)⁻¹*‖G (square 1) u 0‖^2 + t^2*‖G (square 1) u 1‖^2 := by
  have he : G (rectangle t) (transport h u) = chain h (G (square 1) u) :=
    grad_eq (graphs h (grad_mem u))
  rw [he,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  change ‖factor t 0 • pull h (G (square 1) u 0)‖^2 +
    ‖factor t 1 • pull h (G (square 1) u 1)‖^2 = _
  simp [factor,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow]

end FlatContainers.Plane.Dirichlet.TwoShapes
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.unit
#print axioms FlatContainers.Plane.Dirichlet.TwoShapes.derivative
