import Gpt.FlatDomainPlaneCoreExtend
import Gpt.FlatDomainSobTrials

/-!
Physical representatives of real test functions. Each has a canonical
complex image, with both its values and its derivatives identified
almost everywhere for the chosen Haar measure.
-/
noncomputable section
namespace FlatContainers.PlaneCore
open MeasureTheory Set Filter Variational Sob
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set E} {d j : ℕ}

def regular (U : Set E) (f : E → ℝ) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

def core (U : Set E) : Submodule ℝ (E → ℝ) where
  carrier := {f | regular U f}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,hc,hs⟩ ⟨hg,hk,ht⟩
    exact ⟨hf.add hg,hc.add hk,(tsupport_add f g).trans (union_subset hs ht)⟩
  smul_mem' := by
    rintro c f ⟨hf,hc,hs⟩
    have hu : tsupport (c • f) ⊆ tsupport f := tsupport_smul_subset_right (fun _ => c) f
    exact ⟨contDiff_const.smul hf,hc.of_isClosed_subset (isClosed_tsupport _) hu,hu.trans hs⟩

def C (f : E → ℝ) : E → ℂ := fun z => ↑(f z)

lemma as_complex (f : core U) :
    ContDiff ℝ ∞ (C f.val) ∧ HasCompactSupport (C f.val) ∧ tsupport (C f.val) ⊆ U := by
  obtain ⟨hf,hc,hs⟩ := f.property
  have hh : tsupport (C f.val) ⊆ tsupport f.val :=
    tsupport_comp_subset (g:=Complex.ofReal) (by simp) f.val
  exact ⟨Complex.ofRealCLM.contDiff.comp hf,hc.of_isClosed_subset (isClosed_tsupport _) hh,
    hh.trans hs⟩

lemma direction (v : E) (f : core U) : D v (C f.val) = C (D v f.val) := by
  have hf : ContDiff ℝ ∞ f.val := f.property.1
  funext x
  have h := Complex.ofRealCLM.hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ f.val) x v = _
  rw [h.fderiv]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E)

lemma represented (f : core U) :
    ∃ u : (smooth μ e U).domain, u.val =ᵐ[μ] C f.val ∧
      ∀ i, (smooth μ e U).gradient u i =ᵐ[μ] C (D (e i) f.val) := by
  obtain ⟨hf,hc,hs⟩ := as_complex f
  obtain ⟨p,hp,hu,hg⟩ := test_of_smooth μ e hf hc hs
  obtain ⟨u,he⟩ := test_range hp
  subst p
  refine ⟨u,hu,fun i => ?_⟩
  rw [← direction]
  exact hg i

def image (f : core U) := (represented μ e f).choose

lemma image_ae (f : core U) : (image μ e f).val =ᵐ[μ] C f.val :=
  (represented μ e f).choose_spec.1

lemma image_grad (f : core U) (i : Fin d) :
    (smooth μ e U).gradient (image μ e f) i =ᵐ[μ] C (D (e i) f.val) :=
  (represented μ e f).choose_spec.2 i

def lift (U : Set E) : core U →ₗ[ℝ] (smooth μ e U).domain where
  toFun := image μ e
  map_add' f g := by
    refine Subtype.ext (Lp.ext ?_)
    change (image μ e (f+g)).val =ᵐ[μ] ⇑((image μ e f).val + (image μ e g).val)
    refine (image_ae μ e _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [image_ae μ e f,image_ae μ e g] with x hf hg
    simp [C,hf,hg]
  map_smul' c f := by
    refine Subtype.ext (Lp.ext ?_)
    change (image μ e (c • f)).val =ᵐ[μ] ⇑(c • (image μ e f).val)
    refine (image_ae μ e _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [image_ae μ e f] with x hf
    rw [Pi.smul_apply,hf,← Complex.coe_smul]
    simp [C]

lemma lift_inj : Function.Injective (lift μ e U) := by
  intro f g h
  have he := image_ae μ e f
  change image μ e f = image μ e g at h
  rw [h] at he
  have hh := Measure.eq_of_ae_eq (he.symm.trans (image_ae μ e g))
    (as_complex f).1.continuous (as_complex g).1.continuous
  exact Subtype.ext (funext fun x => Complex.ofReal_injective (congrFun hh x))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma parts {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) (t : ℂ →L[ℝ] ℝ) : regular U (t ∘ f) := by
  have hh := tsupport_comp_subset (g:=t) (map_zero t) f
  exact ⟨t.contDiff.comp hf,hc.of_isClosed_subset (isClosed_tsupport _) hh,hh.trans hs⟩

lemma components (u : (smooth μ e U).domain) :
    ∃ f g : core U, u = lift μ e U f + Complex.I • lift μ e U g := by
  obtain ⟨v,hv⟩ := dom_iff.mp u.property
  obtain ⟨w,hw,hc,hs,hu,_⟩ := hv
  let f : core U := ⟨_,parts hw hc hs Complex.reCLM⟩
  let g : core U := ⟨_,parts hw hc hs Complex.imCLM⟩
  refine ⟨f,g,Subtype.ext (Lp.ext ?_)⟩
  change u.val =ᵐ[μ] ⇑((image μ e f).val + Complex.I • (image μ e g).val)
  refine hu.trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [image_ae μ e f,image_ae μ e g,Lp.coeFn_smul Complex.I (image μ e g).val]
    with x h₀ h₁ h₂
  rw [Pi.add_apply,h₀,h₂,Pi.smul_apply,h₁,smul_eq_mul]
  change w x = ((w x).re:ℂ) + Complex.I * ((w x).im:ℂ)
  apply Complex.ext <;> simp

end FlatContainers.PlaneCore

