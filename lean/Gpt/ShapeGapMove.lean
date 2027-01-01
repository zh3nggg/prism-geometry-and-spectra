import Gpt.FlatDomainSobMult
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! Translations and positive dilations on the ambient L² space. -/

noncomputable section
namespace Prism.ShapeGap.Transport
open Real Set Filter MeasureTheory Metric FlatContainers
open scoped ContDiff Topology InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure E} [μ.IsAddHaarMeasure] {t : ℝ}

def back (x : E) (t : ℝ) (z : E) := t⁻¹ • (z + -x)

lemma back_qmp (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (ht : 0 < t) :
    QuasiMeasurePreserving (back x t) μ μ :=
  (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht.ne')).comp
    (measurePreserving_add_right μ (-x)).quasiMeasurePreserving

lemma back_mem (x : E) (ht : 0 < t) (f : Sob.Wave 𝕜 μ) :
    MemLp (f ∘ back x t) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (back_qmp μ x ht))).mpr
  have hf : Integrable (fun z => ‖f z‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have he := (measurePreserving_add_right μ (-x)).integrable_comp_of_integrable
    (hf.comp_smul (inv_ne_zero ht.ne'))
  exact he

def move (𝕜 : Type*) [RCLike 𝕜] (μ : Measure E) [μ.IsAddHaarMeasure]
    (x : E) (ht : 0 < t) : Sob.Wave 𝕜 μ →ₗ[𝕜] Sob.Wave 𝕜 μ := by
  let T (f : Sob.Wave 𝕜 μ) := (back_mem x ht f).toLp _
  have act (f : Sob.Wave 𝕜 μ) : T f =ᵐ[μ] f ∘ back x t := (back_mem x ht f).coeFn_toLp
  refine ⟨⟨T,?_⟩,?_⟩
  · intro f g
    apply Lp.ext
    refine (act (f+g)).trans ?_
    filter_upwards [act f,act g,Lp.coeFn_add (T f) (T g),
      (back_qmp μ x ht).ae (Lp.coeFn_add f g)] with z h1 h2 h3 h4
    rw [Function.comp_apply,h4,Pi.add_apply,h3,Pi.add_apply,h1,h2]
    rfl
  · intro a f
    apply Lp.ext
    change ⇑(T (a • f)) =ᵐ[μ] ⇑(a • T f)
    refine (act (a • f)).trans ?_
    filter_upwards [act f,Lp.coeFn_smul a (T f),
      (back_qmp μ x ht).ae (Lp.coeFn_smul a f)] with z h1 h2 h3
    rw [Function.comp_apply,h3,Pi.smul_apply,h2,Pi.smul_apply,h1]
    rfl

lemma move_ae (x : E) (ht : 0 < t) (f : Sob.Wave 𝕜 μ) :
    move 𝕜 μ x ht f =ᵐ[μ] f ∘ back x t := (back_mem x ht f).coeFn_toLp

lemma move_norm (x : E) (ht : 0 < t) (f : Sob.Wave 𝕜 μ) :
    ‖move 𝕜 μ x ht f‖^2 = t^(Module.finrank ℝ E)*‖f‖^2 := by
  rw [Sob.wave_norm,Sob.wave_norm]
  have hi := integral_add_right_eq_self (μ := μ)
    (fun z => ‖f (t⁻¹ • z)‖^2) (-x)
  have he := Measure.integral_comp_inv_smul_of_nonneg μ (fun z => ‖f z‖^2) ht.le
  rw [smul_eq_mul] at he
  refine Eq.trans ?_ (hi.trans he)
  exact integral_congr_ae ((move_ae x ht f).mono fun _ hz => congrArg (fun v : 𝕜 => ‖v‖^2) hz)

lemma move_inj (x : E) (ht : 0 < t) : Function.Injective (move 𝕜 μ x ht) := by
  intro f g he
  have hn := move_norm x ht (f-g)
  rw [map_sub,he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hn
  have hy : ‖f-g‖^2 = 0 := (mul_eq_zero.mp hn.symm).resolve_left (pow_pos ht _).ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy))

lemma move_continuous (x : E) (ht : 0 < t) : Continuous (move 𝕜 μ x ht) := by
  refine ((move 𝕜 μ x ht).mkContinuous (√(t^(Module.finrank ℝ E))) ?_).continuous
  intro f
  apply le_of_sq_le_sq _ (by positivity)
  rw [move_norm,mul_pow,Real.sq_sqrt (pow_nonneg ht.le _)]

#print axioms move_norm
#print axioms move_continuous


variable {d : ℕ} {e : Fin d → E} {Ω : Set E} {f : Sob.Wave 𝕜 μ}

def both (x : E) (ht : 0 < t) (u : Sob.Pair 𝕜 μ d) : Sob.Pair 𝕜 μ d :=
  (move 𝕜 μ x ht u.1,WithLp.toLp 2 (fun i => t⁻¹ • move 𝕜 μ x ht (u.2 i)))

lemma both_continuous (x : E) (ht : 0 < t) : Continuous (both (𝕜 := 𝕜) (μ := μ) (d := d) x ht) := by
  refine ((move_continuous (𝕜 := 𝕜) (μ := μ) x ht).comp continuous_fst).prodMk ?_
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi ?_))
  intro i
  have hi : Continuous (fun u : Sob.Pair 𝕜 μ d => u.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => Sob.Wave 𝕜 μ) i).comp continuous_snd
  exact (show Continuous (fun _ : Sob.Pair 𝕜 μ d => t⁻¹) from continuous_const).smul
    ((move_continuous (𝕜 := 𝕜) (μ := μ) x ht).comp hi)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma back_deriv (x : E) (t : ℝ) {f : E → 𝕜} (hf : ContDiff ℝ ∞ f)
    (v z : E) :
    Sob.D v (f ∘ back x t) z = t⁻¹ • Sob.D v f (back x t z) := by
  have hd : HasFDerivAt (back x t) (t⁻¹ • ContinuousLinearMap.id ℝ (E)) z :=
    ((hasFDerivAt_id z).add_const (-x)).const_smul t⁻¹
  rw [Sob.D,Sob.D,fderiv_comp _ (hf.differentiable (by simp) _) hd.differentiableAt,
    hd.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (back x t z) (t⁻¹ • v) = _
  rw [map_smul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma back_support (x : E) (ht : 0 < t) {f : E → 𝕜} (hs : tsupport f ⊆ Ω) :
    tsupport (f ∘ back x t) ⊆ x +ᵥ (t • Ω) := by
  have hb : Continuous (back x t) := by unfold back; fun_prop
  have hu : tsupport (f ∘ back x t) ⊆ back x t ⁻¹' tsupport f :=
    closure_minimal (fun _ hz => subset_closure hz) ((isClosed_tsupport f).preimage hb)
  intro z hz
  have h' : back x t z ∈ Ω := hs (hu hz)
  exact ⟨_,⟨_,h',rfl⟩,by
    change x + t • (t⁻¹ • (z + -x)) = z
    rw [smul_inv_smul₀ ht.ne']
    abel⟩

lemma both_test (x : E) (ht : 0 < t) {u : Sob.Pair 𝕜 μ d}
    (hu : u ∈ Sob.test 𝕜 μ e Ω) :
    both x ht u ∈ Sob.test 𝕜 μ e (x +ᵥ (t • Ω)) := by
  obtain ⟨f,hf,hc,hs,he,hg⟩ := hu
  have hb : ContDiff ℝ ∞ (back x t) := by unfold back; fun_prop
  refine ⟨f ∘ back x t,hf.comp hb,
    (hc.comp_smul (inv_ne_zero ht.ne')).comp_homeomorph (Homeomorph.addRight (-x)),
    back_support x ht hs,?_,?_⟩
  · exact (move_ae x ht u.1).trans ((back_qmp μ x ht).ae he)
  · intro i
    change ⇑(t⁻¹ • move 𝕜 μ x ht (u.2 i)) =ᵐ[μ] _
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [move_ae x ht (u.2 i),(back_qmp μ x ht).ae (hg i)] with z hz hz'
    rw [Pi.smul_apply,hz,Function.comp_apply,hz',back_deriv x t hf]

lemma both_graph (x : E) (ht : 0 < t) {u : Sob.Pair 𝕜 μ d}
    (hu : u ∈ Sob.graph 𝕜 μ e Ω) :
    both x ht u ∈ Sob.graph 𝕜 μ e (x +ᵥ (t • Ω)) := by
  have hc : IsClosed (Sob.graph 𝕜 μ e (x +ᵥ (t • Ω)) : Set (Sob.Pair 𝕜 μ d)) :=
    (Sob.test 𝕜 μ e (x +ᵥ (t • Ω))).isClosed_topologicalClosure
  exact closure_minimal (t := both x ht ⁻¹'
    (Sob.graph 𝕜 μ e (x +ᵥ (t • Ω)) : Set (Sob.Pair 𝕜 μ d))) (s := (Sob.test 𝕜 μ e Ω : Set (Sob.Pair 𝕜 μ d)))
    (fun _ h => Sob.test_le (both_test x ht h)) (hc.preimage (both_continuous x ht)) hu

lemma move_allowed (x : E) (ht : 0 < t) (hf : f ∈ Sob.H10 𝕜 μ e Ω) :
    move 𝕜 μ x ht f ∈ Sob.H10 𝕜 μ e (x +ᵥ (t • Ω)) :=
  Sob.dom_iff.mpr ⟨_,both_graph x ht (Sob.grad_mem (⟨f,hf⟩ : Sob.H10 𝕜 μ e Ω))⟩

def transport (x : E) (ht : 0 < t) (u : Sob.H10 𝕜 μ e Ω) :
    Sob.H10 𝕜 μ e (x +ᵥ (t • Ω)) := ⟨_,move_allowed x ht u.property⟩

lemma move_gradient (x : E) (ht : 0 < t) (u : Sob.H10 𝕜 μ e Ω) :
    ‖Sob.grad 𝕜 μ e _ (transport x ht u)‖^2 =
      t⁻¹^2 * (t^(Module.finrank ℝ E) * ‖Sob.grad 𝕜 μ e Ω u‖^2) := by
  have he : Sob.grad 𝕜 μ e _ (transport x ht u) =
      (both x ht (u.val,Sob.grad 𝕜 μ e Ω u)).2 :=
    Sob.grad_eq (both_graph x ht (Sob.grad_mem u))
  rw [he,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖t⁻¹ • move 𝕜 μ x ht (Sob.grad 𝕜 μ e Ω u i)‖^2 = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,move_norm]

#print axioms both_graph
#print axioms move_gradient

end Prism.ShapeGap.Transport
