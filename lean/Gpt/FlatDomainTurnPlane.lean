import Gpt.FlatDomainFKFirst

/-!
Rotation of waves by the inverse of the coordinate rotation.
The underlying product norm is used only for topology. The
quadratic form uses the sum of the two derivative norms squared.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Turn
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j : ℕ} {c s : ℝ}

lemma inverse (h : c^2+s^2 = 1) (z : Point) :
    rot c s (rot c (-s) z) = z := by
  ext <;> simp only [rot,Matrix.toLin_finTwoProd_apply]
  · linarith only [congrArg (fun r : ℝ => r*z.1) h]
  · linarith only [congrArg (fun r : ℝ => r*z.2) h]

lemma reverse (h : c^2+s^2 = 1) (z : Point) :
    rot c (-s) (rot c s z) = z := by
  simpa only [neg_neg] using inverse (s := -s) (by rwa [neg_sq]) z

lemma invert (h : c^2+s^2 = 1) (U : Region) :
    rot c (-s) '' (rot c s '' U) = U := by
  rw [Set.image_image]
  simp only [reverse h,Set.image_id']

lemma measured (h : c^2+s^2 = 1) : MeasurePreserving (rot c (-s)) volume volume := by
  have hm := (rot c (-s)).continuous_of_finiteDimensional.measurable
  refine ⟨hm,Measure.ext fun U hU => ?_⟩
  have he : rot c (-s) ⁻¹' U = rot c s '' U := by
    ext z
    constructor
    · exact fun hz => ⟨_,hz,inverse h z⟩
    · rintro ⟨x,hx,rfl⟩
      exact show rot c (-s) (rot c s x) ∈ U by rwa [reverse h]
  rw [Measure.map_apply hm hU,he,area_rot h]

def pull (h : c^2+s^2 = 1) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (rot c (-s)) (measured h)

lemma pull_ae (h : c^2+s^2 = 1) (u : H) :
    ⇑(pull h u) =ᵐ[volume] u ∘ rot c (-s) :=
  Lp.coeFn_compMeasurePreserving u (measured h)

def mix (x : Point) (v : K) := x.1 • v 0 + x.2 • v 1

def chain (h : c^2+s^2 = 1) (v : K) : K :=
  WithLp.toLp 2 (fun i => pull h (mix (rot c (-s) (axes i)) v))

lemma energy (h : c^2+s^2 = 1) (v : K) : ‖chain h v‖^2 = ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Fin.sum_univ_two]
  change ‖pull h (mix (rot c (-s) (axes 0)) v)‖^2 +
    ‖pull h (mix (rot c (-s) (axes 1)) v)‖^2 = _
  rw [(pull h).norm_map,(pull h).norm_map]
  have h0 : rot c (-s) (axes 0) = (c,s) := by
    simp [rot,Matrix.toLin_finTwoProd_apply,axes]
  have h1 : rot c (-s) (axes 1) = (-s,c) := by
    simp [rot,Matrix.toLin_finTwoProd_apply,axes]
  simp only [h0,h1,mix,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linarith only [congrArg (fun r : ℝ => r * (‖v 0‖^2+‖v 1‖^2)) h]

def both (h : c^2+s^2 = 1) (t : H × K) := (pull h t.1,chain h t.2)

lemma both_cont (h : c^2+s^2 = 1) : Continuous (both h) := by
  refine ((pull h).continuous.comp continuous_fst).prodMk ?_
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi ?_))
  intro i
  have hv (l : Fin 2) : Continuous (fun t : H × K => t.2 l) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => H) l).comp continuous_snd
  let x := rot c (-s) (axes i)
  have he (r : ℝ) : Continuous (fun _ : H × K => r) := continuous_const
  exact (pull h).continuous.comp (((he x.1).smul (hv 0)).add ((he x.2).smul (hv 1)))

end FlatContainers.Plane.Dirichlet.Turn
#print axioms FlatContainers.Plane.Dirichlet.Turn.measured
#print axioms FlatContainers.Plane.Dirichlet.Turn.energy
end


/-!
Rotation acts on the entire closed Dirichlet graph. It suffices to
rotate a smooth compact test function, use the chain rule, and take
limits in the wave and gradient spaces together.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Turn
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j : ℕ} {c s : ℝ}

lemma support (h : c^2+s^2 = 1) {f : Point → ℂ} (hs : tsupport f ⊆ U) :
    tsupport (f ∘ rot c (-s)) ⊆ rot c s '' U := by
  have hu : tsupport (f ∘ rot c (-s)) ⊆ rot c (-s) ⁻¹' tsupport f :=
    closure_minimal (fun _ hz => subset_closure hz)
      ((isClosed_tsupport f).preimage (rot c (-s)).continuous_of_finiteDimensional)
  exact fun z hz => ⟨_,hs (hu hz),inverse h z⟩

lemma partials {f : Point → ℂ} (hf : ContDiff ℝ ∞ f) (z : Point) (i : Fin 2) :
    D (axes i) (f ∘ rot c (-s)) z =
      (rot c (-s) (axes i)).1 • D (axes 0) f (rot c (-s) z) +
      (rot c (-s) (axes i)).2 • D (axes 1) f (rot c (-s) z) := by
  let T := (rot c (-s)).toContinuousLinearMap
  have ht : HasFDerivAt (rot c (-s)) T z := T.hasFDerivAt
  have he (v : Point) : v.1 • axes 0 + v.2 • axes 1 = v := by
    ext <;> simp [axes]
  rw [D,D,D,fderiv_comp _ (hf.differentiable (by simp) _) ht.differentiableAt,
    ht.fderiv,ContinuousLinearMap.comp_apply,← map_smul,← map_smul,← map_add,he]
  rfl

lemma tests (h : c^2+s^2 = 1) {t : H × K} (ht : t ∈ test ℂ volume axes U) :
    both h t ∈ test ℂ volume axes (rot c s '' U) := by
  obtain ⟨f,hf,hc,hs,he,hg⟩ := ht
  have ht : ContDiff ℝ ∞ (rot c (-s)) := (rot c (-s)).toContinuousLinearMap.contDiff
  have hk : HasCompactSupport (f ∘ rot c (-s)) :=
    (hc.image (rot c s).continuous_of_finiteDimensional).of_isClosed_subset
      (isClosed_tsupport _) (support h Subset.rfl)
  refine ⟨_,hf.comp ht,hk,support h hs,?_,?_⟩
  · exact (pull_ae h t.1).trans ((measured h).quasiMeasurePreserving.ae he)
  · intro i
    let x := rot c (-s) (axes i)
    have hm : ⇑(mix x t.2) =ᵐ[volume]
        fun z => x.1 • D (axes 0) f z + x.2 • D (axes 1) f z := by
      unfold mix
      refine (Lp.coeFn_add _ _).trans ?_
      filter_upwards [Lp.coeFn_smul x.1 (t.2 0),Lp.coeFn_smul x.2 (t.2 1),hg 0,hg 1]
        with z h1 h2 h3 h4
      rw [Pi.add_apply,h1,h2,Pi.smul_apply,Pi.smul_apply,h3,h4]
    refine (pull_ae h (mix x t.2)).trans ?_
    filter_upwards [(measured h).quasiMeasurePreserving.ae hm] with z hz
    rw [Function.comp_apply,hz,partials hf]

lemma graphs (h : c^2+s^2 = 1) {t : H × K} (ht : t ∈ graph ℂ volume axes U) :
    both h t ∈ graph ℂ volume axes (rot c s '' U) := by
  have hc : IsClosed (graph ℂ volume axes (rot c s '' U) : Set (H × K)) :=
    (test ℂ volume axes (rot c s '' U)).isClosed_topologicalClosure
  exact closure_minimal (t := both h ⁻¹' (graph ℂ volume axes (rot c s '' U) : Set (H × K)))
    (s := (test ℂ volume axes U : Set (H × K))) (fun _ hp => test_le (tests h hp))
    (hc.preimage (both_cont h)) ht

def transport (U : Region) (h : c^2+s^2 = 1) : Domain U →ₗ[ℂ] Domain (rot c s '' U) :=
  ((pull h).toLinearMap.comp (Domain U).subtype).codRestrict _
    (fun u => dom_iff.mpr ⟨_,graphs h (grad_mem u)⟩)

lemma norm (h : c^2+s^2 = 1) (u : Domain U) :
    ‖transport U h u‖ = ‖u‖ := (pull h).norm_map _

lemma derivative (h : c^2+s^2 = 1) (u : Domain U) :
    ‖G (rot c s '' U) (transport U h u)‖^2 = ‖G U u‖^2 := by
  have he : G (rot c s '' U) (transport U h u) = chain h (G U u) :=
    grad_eq (graphs h (grad_mem u))
  rw [he,energy]

end FlatContainers.Plane.Dirichlet.Turn
#print axioms FlatContainers.Plane.Dirichlet.Turn.graphs
#print axioms FlatContainers.Plane.Dirichlet.Turn.derivative
end
