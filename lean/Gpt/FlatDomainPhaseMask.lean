import Gpt.FlatDomainPhaseRead
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
A smooth two-cell partition. The two boundary pieces add to the
identity, including the derivative term in the product rule.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable (c : Deck)

def ramp (x : ℝ) := smoothTransition (2*x/c.P-1/2)

def mask (x : Point) := ramp c x.1 - ramp c (x.1-c.P)

lemma ramp_zero {x : ℝ} (h : x ≤ c.P/4) : ramp c x = 0 := by
  apply smoothTransition.zero_of_nonpos
  rw [sub_nonpos,div_le_iff₀ c.pos]
  linarith

lemma ramp_one {x : ℝ} (h : 3*c.P/4 ≤ x) : ramp c x = 1 := by
  apply smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ c.pos]
  linarith

lemma mask_bound (x : Point) : 0 ≤ mask c x ∧ mask c x ≤ 1 := by
  refine ⟨sub_nonneg.mpr (smoothTransition.monotone ?_),?_⟩
  · have := c.pos
    gcongr
    linarith
  exact (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)

lemma mask_smooth : ContDiff ℝ ∞ (mask c) := by
  unfold mask ramp
  fun_prop

lemma mask_support : tsupport (mask c) ⊆ strip 0 (c.P+c.P) := by
  apply subset_trans (closure_minimal (s:=Function.support (mask c))
    (t:= Prod.fst ⁻¹' Icc (c.P/4) (7*c.P/4)) ?_ (isClosed_Icc.preimage continuous_fst))
  · intro x hx
    change c.P/4 ≤ x.1 ∧ x.1 ≤ 7*c.P/4 at hx
    change 0 < x.1 ∧ x.1 < c.P+c.P
    constructor <;> linarith [c.pos]
  intro x hx
  change mask c x ≠ 0 at hx
  change c.P/4 ≤ x.1 ∧ x.1 ≤ 7*c.P/4
  constructor
  · by_contra! h
    exact hx (by rw [mask,ramp_zero c h.le,ramp_zero c (by linarith [c.pos]),sub_self])
  by_contra! h
  exact hx (by rw [mask,ramp_one c (by linarith [c.pos]),ramp_one c (by linarith),sub_self])

lemma mask_step {x : Point} (hx : x ∈ strip 0 c.P) :
    mask c (x+c.step) = 1 - mask c x := by
  change 0 < x.1 ∧ x.1 < c.P at hx
  change ramp c (x.1+c.P) - ramp c (x.1+c.P-c.P) = 1 - (ramp c x.1-ramp c (x.1-c.P))
  rw [add_sub_cancel_right,ramp_one c (by linarith [c.pos]),
    ramp_zero c (x:=x.1-c.P) (by linarith [c.pos]),sub_zero]

lemma mask_deriv_step {x : Point} (hx : x ∈ strip 0 c.P) (j : Fin 2) :
    D (axes j) (mask c) (x+c.step) = - D (axes j) (mask c) x := by
  have hh : (fun y => mask c (y+c.step)) =ᶠ[𝓝 x] fun y => 1 - mask c y := by
    filter_upwards [(strip_open _ _).mem_nhds hx] with y hy
    exact mask_step c hy
  rw [D,D,← fderiv_comp_add_right c.step,hh.fderiv_eq,fderiv_const_sub]
  rfl

lemma mask_deriv_bound (j : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |D (axes j) (mask c) x| ≤ B := by
  have hc : Continuous (fun t : ℝ => D (axes j) (mask c) (t,0)) :=
    (continuous_D (mask_smooth c) _).comp (continuous_id.prodMk continuous_const)
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc 0 (c.P+c.P))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun x => ?_⟩
  by_cases hx : x ∈ strip 0 (c.P+c.P)
  · have he : (fun y : Point => mask c (y+(0,x.2))) = mask c := by
      ext z
      simp only [mask,Prod.fst_add,add_zero]
    have hh : D (axes j) (mask c) x = D (axes j) (mask c) (x.1,0) := by
      have hh := congrArg (fun f => fderiv ℝ f (x.1,0) (axes j)) he
      simp only [fderiv_comp_add_right,Prod.mk_add_mk,add_zero,zero_add] at hh
      exact hh
    rw [hh,← Real.norm_eq_abs]
    exact (hB x.1 (Ioo_subset_Icc_self hx)).trans (le_max_right _ _)
  have he : D (axes j) (mask c) x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (mask_support c (tsupport_fderiv_apply_subset ℝ _ h)))
  rw [he,abs_zero]
  exact le_max_left _ _

lemma mask_price :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j, Bound volume M (D (axes j) (mask c)) := by
  choose B hB h using mask_deriv_bound c
  have hh : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB j
  refine ⟨1 + ∑ j, B j,le_add_of_nonneg_right hh,fun j => ⟨
    (continuous_D (mask_smooth c) _).aestronglyMeasurable,?_⟩⟩
  filter_upwards with x
  exact (h j x).trans ((Finset.single_le_sum (f:=B) (fun i _ => hB i)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))

def M := (mask_price c).choose

lemma M_ge : 1 ≤ M c := (mask_price c).choose_spec.1

lemma mask_D (j : Fin 2) : Bound volume (M c) (D (axes j) (mask c)) :=
  (mask_price c).choose_spec.2 j

lemma mask_le : Bound volume (M c) (mask c) := by
  refine ⟨(mask_smooth c).continuous.aestronglyMeasurable,?_⟩
  filter_upwards with x
  rw [abs_of_nonneg (mask_bound c x).1]
  exact (mask_bound c x).2.trans (M_ge c)

def J (p : State) := Deck.jet (mask_le c) (mask_D c) p

lemma J_cont : Continuous (J c) :=
  Bound.continuous_lift (ψ := fun i => D (axes i) (mask c)) (mask_le c) (mask_D c)

lemma J_inside {p : State} (h : transfer (clip 0 c.P) p = p) :
    transfer (clip 0 c.P) (J c p) = J c p := by
  rw [J,Deck.commute_clip,h]

end FlatContainers.Phase.Cells
