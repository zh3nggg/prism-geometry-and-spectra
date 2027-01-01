import Gpt.FlatDomainPlaneCoreMin
import Gpt.FlatDomainSobPlane

/-!
A real test plane admits a nonzero vector with balanced squared mass
on its two nodal sets. Only compactly supported smooth tests occur.
-/
noncomputable section
namespace FlatContainers.PlaneCore.Positive
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {f g : Point → ℝ} {d : ℝ}

def half (f : Point → ℝ) (x : Point) := max (f x) 0

def part (f : Point → ℝ) := mass volume (half f)

lemma split (hf : regular U f) : part f + part (-f) = mass volume f := by
  have hh (g : Point → ℝ) (hg : regular U g) :
      Integrable (fun x => half g x ^ 2) volume :=
    ((hg.1.continuous.max continuous_const).pow 2).integrable_of_hasCompactSupport
      (hg.2.1.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset (g:=fun t : ℝ => max t 0 ^ 2) (by simp) _))
  have hn : regular U (-f) := (PlaneCore.core U).neg_mem hf
  unfold part mass
  rw [← integral_add (hh f hf) (hh _ hn)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [half,Pi.neg_apply]
  rcases le_total (f x) 0 with hx|hx
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
    ring
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
    ring

def path (f g : Point → ℝ) (t : ℝ) := t • f + (1-t^2) • g

lemma continuous_part (hf : regular U f) (hg : regular U g) :
    Continuous (fun t => part (path f g t)) := by
  let S := tsupport f ∪ tsupport g
  let A (t : ℝ) (x : Point) := half (path f g t) x ^ 2
  have ha : Continuous (Function.uncurry A) := by
    have := hf.1.continuous
    have := hg.1.continuous
    change Continuous (fun p : ℝ × Point =>
      max (p.1*f p.2+(1-p.1^2)*g p.2) 0 ^ 2)
    fun_prop
  have he (t : ℝ) : part (path f g t) = ∫ x in S, A t x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h₀ : x ∉ tsupport f := fun h => hx (Or.inl h)
    have h₁ : x ∉ tsupport g := fun h => hx (Or.inr h)
    simp [A,half,path,image_eq_zero_of_notMem_tsupport h₀,image_eq_zero_of_notMem_tsupport h₁]
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous ha (hf.2.1.union hg.2.1)

lemma both (hf : regular U f) (hg : regular U g) :
    ∃ t, part (path f g t) = part (-path f g t) := by
  have hp := continuous_part hf hg
  have hm : Continuous (fun t => part (-path f g t)) := by
    have hf' : regular U (-f) := (PlaneCore.core U).neg_mem hf
    have hg' : regular U (-g) := (PlaneCore.core U).neg_mem hg
    convert continuous_part hf' hg' using 1
    funext t
    simp [path,add_comm]
  have hw : path f g (-1) = -path f g 1 := by simp [path]
  have hz : -path f g (-1) = path f g 1 := by rw [hw,neg_neg]
  rcases le_total (part (path f g 1)) (part (-path f g 1)) with hh|hh
  · exact intermediate_value_univ₂ hp hm hh
      (show part (-path f g (-1)) ≤ part (path f g (-1)) by rw [hz,hw]; exact hh)
  · exact intermediate_value_univ₂ hp hm
      (show part (path f g (-1)) ≤ part (-path f g (-1)) by rw [hz,hw]; exact hh) hh

lemma balance (B : (Fin 2 → ℝ) →ₗ[ℝ] PlaneCore.core U) :
    ∃ x, x ≠ 0 ∧ part (B x).val = part (-(B x).val) := by
  let a : Fin 2 → ℝ := ![1,0]
  let b : Fin 2 → ℝ := ![0,1]
  obtain ⟨t,ht⟩ := both (f:=(B a).val) (g:=(B b).val) (U:=U)
    (B a).property (B b).property
  refine ⟨t • a + (1-t^2) • b,?_,?_⟩
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [a,b] at h₀ h₁
    simp [h₀] at h₁
  · rw [map_add,map_smul,map_smul]
    exact ht

end FlatContainers.PlaneCore.Positive

