import Gpt.FlatDomainPhaseMeter
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
Bounded complex modulation and its action on first jets. All equalities
between raw representatives of waves are asserted almost everywhere.
-/
noncomputable section
namespace FlatContainers.Phase.Gauge
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

def line (t : ℝ) : Point →L[ℝ] ℂ :=
  ((t:ℂ)*Complex.I) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

def carrier (t : ℝ) (x : Point) := Complex.exp (line t x)

variable (t : ℝ)

lemma carrier_eq (x : Point) : carrier t x = Complex.exp (↑(t*x.1)*Complex.I) := by
  unfold carrier
  congr 1
  change (t:ℂ)*Complex.I*x.1 = _
  push_cast
  ring

lemma unit (x : Point) : ‖carrier t x‖ = 1 := by
  rw [carrier_eq,Complex.norm_exp_ofReal_mul_I]

lemma add (x y : Point) : carrier t (x+y) = carrier t x * carrier t y := by
  simp only [carrier,map_add,Complex.exp_add]

lemma smooth : ContDiff ℝ ∞ (carrier t) := (line t).contDiff.cexp

lemma derivative (x v : Point) : D v (carrier t) x = carrier t x * line t v := by
  unfold D carrier
  rw [((line t).hasFDerivAt.cexp).fderiv]
  rfl

lemma mem (u : H) : MemLp (fun x => carrier t x * u x) 2 volume := by
  have hm := (smooth t).continuous.aestronglyMeasurable (μ:=volume)
  refine (Lp.memLp u).of_le (hm.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards with x
  rw [norm_mul,unit,one_mul]

def raw : H →ₗ[ℂ] H where
  toFun u := (mem t u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (mem t (u+v)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [Lp.coeFn_add u v,(mem t u).coeFn_toLp,(mem t v).coeFn_toLp]
      with x hx hu hv
    rw [hx,Pi.add_apply,Pi.add_apply,hu,hv,mul_add]
  map_smul' c u := by
    apply Lp.ext
    refine (mem t (c • u)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [Lp.coeFn_smul c u,(mem t u).coeFn_toLp] with x hx hu
    simp only [hx,Pi.smul_apply,hu,smul_eq_mul,RingHom.id_apply]
    ring

lemma raw_norm (u : H) : ‖raw t u‖ = ‖u‖ := by
  have h : ‖raw t u‖^2 = ‖u‖^2 := by
    rw [wave_norm,wave_norm]
    apply integral_congr_ae
    have hh : ⇑(raw t u) =ᵐ[volume] (fun x => carrier t x * u x) := (mem t u).coeFn_toLp
    filter_upwards [hh] with x hx
    rw [hx,norm_mul,unit,one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def shift : H →L[ℂ] H :=
  (raw t).mkContinuous 1 (fun u => by rw [raw_norm,one_mul])

lemma act (u : H) : ⇑(shift t u) =ᵐ[volume] (fun x => carrier t x * u x) :=
  (mem t u).coeFn_toLp

lemma isometry (u : H) : ‖shift t u‖ = ‖u‖ := raw_norm t u

def bend (p : State) : State :=
  (p.1,WithLp.toLp 2 fun i => p.2 i + line t (axes i) • p.1)

def jet (p : State) := transfer (shift t) (bend t p)

lemma jet_fst (p : State) : (jet t p).1 = shift t p.1 := rfl

lemma jet_snd (p : State) (i : Fin 2) :
    (jet t p).2 i = shift t (p.2 i + line t (axes i) • p.1) := rfl

lemma continuity : Continuous (jet t) := by
  apply (transfer (shift t)).continuous.comp
  unfold bend
  refine continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi ?_))
  intro i
  exact ((PiLp.continuous_apply 2 _ i).comp continuous_snd).add (continuous_fst.const_smul (line t (axes i)))

lemma norm_K (p : State) : ‖(jet t p).2‖ ≤ ‖p.2‖ + |t| * ‖p.1‖ := by
  let w : K := WithLp.toLp 2 fun i => line t (axes i) • p.1
  have hw : ‖w‖ = |t| * ‖p.1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
    have ha : line t (axes 0) = (t:ℂ)*Complex.I := by simp [line,axes]
    have hb : line t (axes 1) = 0 := by simp [line,axes]
    simp [w,ha,hb,norm_smul,Real.norm_eq_abs]
  have he : ‖(jet t p).2‖ = ‖p.2+w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => by rw [jet_snd,isometry]; rfl
  rw [he,← hw]
  exact norm_add_le _ _

lemma test {p : State} {U : Region} (hp : p ∈ Sob.test ℂ volume axes U) :
    jet t p ∈ Sob.test ℂ volume axes U := by
  obtain ⟨f,hf,hc,hs,hu,hg⟩ := hp
  have hs' : tsupport (carrier t * f) ⊆ tsupport f := tsupport_mul_subset_right
  refine ⟨carrier t*f,(smooth t).mul hf,hc.of_isClosed_subset (isClosed_tsupport _) hs',
    hs'.trans hs,?_,?_⟩
  · rw [jet_fst]
    filter_upwards [act t p.1,hu] with x hx hf
    rw [hx,hf,Pi.mul_apply]
  intro i
  rw [jet_snd]
  let a := line t (axes i)
  filter_upwards [act t (p.2 i + a • p.1),Lp.coeFn_add (p.2 i) (a • p.1),
    Lp.coeFn_smul a p.1,hu,hg i] with x h₀ h₁ h₂ h₃ h₄
  have hdf := (hf.differentiable (by simp) x)
  have hdc := ((smooth t).differentiable (by simp) x)
  change shift t (p.2 i + a • p.1) x = _
  rw [h₀,h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,h₄,smul_eq_mul]
  have hh : D (axes i) (carrier t*f) x =
      carrier t x*D (axes i) f x+f x*D (axes i) (carrier t) x := by
    unfold D
    rw [fderiv_mul hdc hdf]
    rfl
  rw [hh,derivative]
  unfold a
  ring

end FlatContainers.Phase.Gauge

