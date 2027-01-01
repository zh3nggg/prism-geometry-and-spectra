import Gpt.FlatDomainCylWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Gpt.FlatDomainSobFirst

/-!
Two half-period displaced slits. The absolute sine factors preserve
the phase and give a partition of unity in squared modulus. Neither
factor is smooth on all of the cylinder.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable (c : Deck)

def freq := π / c.P

lemma pos_freq : 0 < c.freq := div_pos Real.pi_pos c.pos

lemma freq_mul : c.freq * c.P = π := div_mul_cancel₀ _ c.pos.ne'

def tone (t : ℝ) : Weight c where
  w x := |Real.sin (c.freq*x.1+t)|
  per x := by
    change |Real.sin (c.freq*(x.1+c.P)+t)| = _
    rw [mul_add,c.freq_mul,add_right_comm,Real.sin_add_pi,abs_neg]
  L := ⟨c.freq,c.pos_freq.le⟩
  lip := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := Real.lipschitzWith_sin.dist_le_mul (c.freq*x.1+t) (c.freq*y.1+t)
    simp only [NNReal.coe_one,one_mul,dist_add_right,Real.dist_eq,← mul_sub,abs_mul,
      abs_of_pos c.pos_freq] at h
    rw [Real.dist_eq]
    refine ((abs_abs_sub_abs_le _ _).trans h).trans (mul_le_mul_of_nonneg_left ?_ c.pos_freq.le)
    rw [← Real.dist_eq]
    exact le_max_left _ _
  nonneg _ := abs_nonneg _
  C := 1
  bound _ := by rw [abs_abs]; exact Real.abs_sin_le_one _

def left := c.tone 0
def right := c.tone (π/2)

lemma left_eq (x : Point) : c.left.w x = |Real.sin (c.freq*x.1)| := by
  simp [left,tone]

lemma right_eq (x : Point) : c.right.w x = |Real.cos (c.freq*x.1)| := by
  simp [right,tone,Real.sin_add_pi_div_two]

lemma left_zero (y : ℝ) : c.left.w (0,y) = 0 := by simp [left_eq]

lemma right_zero (y : ℝ) : c.right.w (c.P/2,y) = 0 := by
  rw [right_eq,← mul_div_assoc,c.freq_mul,Real.cos_pi_div_two,abs_zero]

lemma left_positive {x : Point} (hx : x ∈ strip 0 c.P) : 0 < c.left.w x := by
  have hh : c.freq * x.1 < π :=
    (mul_lt_mul_of_pos_left hx.2 c.pos_freq).trans_eq c.freq_mul
  rw [left_eq]
  exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (mul_pos c.pos_freq hx.1) hh).ne'

lemma partition (x : Point) : c.left.w x ^ 2 + c.right.w x ^ 2 = 1 := by
  rw [left_eq,right_eq,sq_abs,sq_abs,Real.sin_sq_add_cos_sq]

lemma split_wave (u : H) :
    c.left.wave (c.left.wave u) + c.right.wave (c.right.wave u) = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (c.left.wave (c.left.wave u)) (c.right.wave (c.right.wave u)),
    c.left.scheme.bounded.act (c.left.wave u),c.right.scheme.bounded.act (c.right.wave u),
    c.left.scheme.bounded.act u,c.right.scheme.bounded.act u] with x hx h₁ h₂ h₃ h₄
  simp only [Weight.wave] at *
  rw [hx,Pi.add_apply,h₁,h₂,h₃,h₄,smul_smul,smul_smul,← add_smul,← sq,← sq,c.partition,one_smul]

lemma split_sq (u : H) : ‖c.left.wave u‖^2 + ‖c.right.wave u‖^2 = ‖u‖^2 := by
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [← map_add]
  congr 1
  change ⟪c.left.scheme.bounded.mul ℂ u,c.left.wave u⟫_ℂ +
      ⟪c.right.scheme.bounded.mul ℂ u,c.right.wave u⟫_ℂ = _
  rw [c.left.scheme.bounded.self,c.right.scheme.bounded.self,← inner_add_right]
  exact congrArg (fun w : H => ⟪u,w⟫_ℂ) (c.split_wave u)

lemma tone_slope (t : ℝ) (x : Point) :
    (∑ i, D (axes i) (c.tone t).w x ^ 2) ≤
       c.freq^2 * Real.cos (c.freq*x.1+t)^2 := by
  let s (z : Point) := Real.sin (c.freq*z.1+t)
  have he : (∑ i, D (axes i) s x ^ 2) =
      c.freq^2 * Real.cos (c.freq*x.1+t)^2 := by
    have hh := ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)).const_smul
      c.freq).add_const t).sin
    have hg : fderiv ℝ s x = _ := hh.fderiv
    simp [Fin.sum_univ_two,D,hg,axes]
    ring
  rw [← he]
  change (∑ i, D (axes i) (fun z => |s z|) x ^ 2) ≤ _
  have hs : Continuous s := by unfold s; fun_prop
  rcases lt_trichotomy (s x) 0 with h|h|h
  · have hh : (fun z => |s z|) =ᶠ[𝓝 x] -s := by
      filter_upwards [hs.continuousAt.eventually (gt_mem_nhds h)] with z hz
      exact abs_of_neg hz
    apply Finset.sum_le_sum
    intro i _
    rw [D,D,hh.fderiv_eq,fderiv_neg]
    change (-(fderiv ℝ s x (axes i)))^2 ≤ _
    exact (neg_sq _).le
  · have hm : IsLocalMin (fun z => |s z|) x :=
      Eventually.of_forall fun y => by simp [h]
    apply Finset.sum_le_sum
    intro i _
    rw [D,hm.fderiv_eq_zero]
    change (0 : ℝ)^2 ≤ _
    exact (by norm_num : (0:ℝ)^2 ≤ 0).trans (sq_nonneg _)
  · have hh : (fun z => |s z|) =ᶠ[𝓝 x] s := by
      filter_upwards [hs.continuousAt.eventually (lt_mem_nhds h)] with z hz
      exact abs_of_pos hz
    simp only [D,hh.fderiv_eq,le_refl]

lemma sum_slope (x : Point) :
    (∑ i, D (axes i) c.left.w x ^ 2) + (∑ i, D (axes i) c.right.w x ^ 2) ≤ c.freq^2 := by
  refine (add_le_add (c.tone_slope 0 x) (c.tone_slope (π/2) x)).trans_eq ?_
  rw [add_zero,Real.cos_add_pi_div_two,neg_sq,← mul_add,add_comm,Real.sin_sq_add_cos_sq,mul_one]

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.split_sq
#print axioms FlatContainers.Plane.Roll.Deck.sum_slope
end


/-!
The base-slit sine is positive on the whole open strip. This gives
uniqueness of the weak gradient, and identifies the closed subspace
as the graph of a linear operator on the ambient L² space.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck

variable (c : Deck) {U V : Region} {u : H} {g h : K} {b : ℝ} {p : State}

lemma left_open (hp : p ∈ c.closed U) :
    c.left.lift p ∈ graph ℂ volume axes (c.slit U 0) := by
  have hh := c.left.opened (b := 0) ⟨le_rfl,c.pos.le⟩ c.left_zero inter_subset_left hp
  have ht := c.inside (c.left.preserves hp)
  have he : transfer (c.chart 0) (c.left.lift p) = c.left.lift p :=
    Prod.ext (c.chart_base ht.1) (PiLp.ext fun i => c.chart_base (ht.2 i))
  rwa [he] at hh

lemma wave_inj {v : H} (hu : clip 0 c.P u = u) (hv : clip 0 c.P v = v)
    (he : c.left.wave u = c.left.wave v) : u = v := by
  have hf := c.left.scheme.bounded.act u
  change ⇑(c.left.wave u) =ᵐ[volume] _ at hf
  rw [he] at hf
  apply Lp.ext
  filter_upwards [hf,c.left.scheme.bounded.act v,clip_eq.mp hu,clip_eq.mp hv,band_ae 0 c.P]
    with x hx hy ho ho' hi
  by_cases hh : x ∈ band 0 c.P
  · have hn := (c.left_positive (hi.mp hh)).ne'
    exact smul_right_injective ℂ hn (hx.symm.trans hy)
  · rw [ho hh,ho' hh]

lemma single_grad (hg : (u,g) ∈ c.closed U) (hh : (u,h) ∈ c.closed U) : g = h := by
  have he : (c.left.lift (u,g)).2 = (c.left.lift (u,h)).2 :=
    Sob.unique (c.left_open hg) (c.left_open hh)
  apply PiLp.ext
  intro i
  apply c.wave_inj ((c.inside hg).2 i) ((c.inside hh).2 i)
  have ht : c.left.wave (g i) + c.left.slope i u =
      c.left.wave (h i) + c.left.slope i u := congrArg (fun r : K => r i) he
  exact add_right_cancel ht

def space (U : Region) := dom (c.closed U)

def select (u : c.space U) : K := (dom_iff.mp u.property).choose

lemma select_mem (v : c.space U) : (v.val,c.select v) ∈ c.closed U :=
  (dom_iff.mp v.property).choose_spec

def grad (U : Region) : c.space U →ₗ[ℂ] K where
  toFun := c.select
  map_add' u v := c.single_grad (c.select_mem (u+v))
    ((c.closed U).add_mem (c.select_mem u) (c.select_mem v))
  map_smul' t v := c.single_grad (c.select_mem (t • v))
    ((c.closed U).smul_mem _ (c.select_mem v))

lemma grad_mem (v : c.space U) : (v.val,c.grad U v) ∈ c.closed U := c.select_mem v

lemma grad_eq {v : c.space U} (hh : (v.val,h) ∈ c.closed U) : c.grad U v = h :=
  c.single_grad (c.grad_mem v) hh

def form (U : Region) : Form H K := ⟨c.space U,c.grad U⟩

def eigen (U : Region) (n : ℕ) := (c.form U).level n

lemma slit_trial {a : ℝ} {j : ℕ} (hu : c.Periodic U)
    (ha : a ∈ (Dirichlet.form (c.slit U 0)).admissible j) :
    a ∈ (c.form U).admissible j := by
  let I : Domain (c.slit U 0) →ₗ[ℂ] c.space U :=
    Submodule.inclusion (Submodule.map_mono (c.slit_inclusion hu))
  obtain ⟨ha,R,hr,he⟩ := ha
  refine ⟨ha,I.comp R,?_,?_⟩
  · intro x y heq
    exact hr (Subtype.ext (congrArg (fun z : c.space U => z.val) heq))
  · intro x
    have hh : c.grad U (I (R x)) = G (c.slit U 0) (R x) :=
      c.grad_eq (c.slit_inclusion hu (Sob.grad_mem (R x)))
    change ‖c.grad U (I (R x))‖^2 ≤ a * ‖I (R x)‖^2
    rw [hh]
    exact he x

lemma trials (hu : c.Periodic U) (hv : Body (c.slit U 0)) (j : ℕ) :
    ((c.form U).admissible j).Nonempty := by
  obtain ⟨a,ha⟩ := finite_trials volume axes hv.opens hv.inhabited j
  exact ⟨a,c.slit_trial hu ha⟩

theorem reverse (hu : c.Periodic U) (hv : Body (c.slit U 0)) (j : ℕ) :
    c.eigen U j ≤ Dirichlet.eigen (c.slit U 0) j :=
  le_csInf (show ((Dirichlet.form (c.slit U 0)).admissible j).Nonempty from
    finite_trials volume axes hv.opens hv.inhabited j)
    (fun _ ha => (c.form U).minmax (c.slit_trial hu ha))

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.single_grad
#print axioms FlatContainers.Plane.Roll.Deck.reverse
