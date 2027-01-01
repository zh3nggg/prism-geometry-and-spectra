import Gpt.FlatDomainSobMult
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
The uniform L² translation estimate. Everything up to the final compactness
argument takes place on the smooth test graph. No regularity of the domain
will be necessary.
-/

noncomputable section
namespace Prism.ShapeGap.Compactness
open Set Filter MeasureTheory Metric FlatContainers
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure E} [μ.IsAddHaarMeasure] {d : ℕ}

lemma sq_average {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → 𝕜} (hi : Integrable f ν) (hj : Integrable (fun x => ‖f x‖^2) ν)
    (hp : 0 < ν.real univ) :
    ‖∫ x, f x ∂ν‖^2 ≤ ν.real univ * ∫ x, ‖f x‖^2 ∂ν := by
  let a := ‖∫ x, f x ∂ν‖
  let b := ν.real univ
  have he := integral_mono ((hi.norm.const_mul (2*a*b))) ((hj.const_mul (b^2)).add
    (integrable_const (a^2))) (fun x => show 2*a*b*‖f x‖ ≤ b^2*‖f x‖^2+a^2 from
      by nlinarith [sq_nonneg (b*‖f x‖-a)])
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add (hj.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,smul_eq_mul] at he
  have hm := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (μ := ν) f)
    (show 0 ≤ 2*a*b from mul_nonneg (by unfold a; positivity) hp.le)
  change 2*a*b*a ≤ _ at hm
  change _ ≤ b^2 * _ + b * a^2 at he
  change a^2 ≤ b * _
  apply le_of_mul_le_mul_left _ hp
  change b*a^2 ≤ b*(b*_)
  linarith only [hm,he]

lemma shifted {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {g : E → ℝ} (hg : Integrable g μ) {h : X → E}
    (hm : AEStronglyMeasurable (fun z : E × X => g (z.1 + h z.2)) (μ.prod ν)) :
    Integrable (fun z : E × X => g (z.1 + h z.2)) (μ.prod ν) := by
  refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall fun x =>
    (measurePreserving_add_right μ (h x)).integrable_comp_of_integrable hg,?_⟩
  have he (t : X) : (∫ x, ‖g (x+h t)‖ ∂μ) = ∫ x, ‖g x‖ ∂μ :=
    integral_add_right_eq_self (fun x => ‖g x‖) _
  simp_rw [he]
  exact integrable_const _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma along {f : E → 𝕜} (hf : ContDiff ℝ ∞ f) (x y : E) :
    ‖f (x+y)-f x‖^2 ≤ ∫ t in Icc (0:ℝ) 1, ‖Sob.D y f (x+t • y)‖^2 ∂volume := by
  let g (t : ℝ) := Sob.D y f (x+t • y)
  have hc : Continuous g := (Sob.continuous_D hf y).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f (x+t • y)) (g t) t := by
    have hu : HasDerivAt (fun t : ℝ => x+t • y) y t := by
      simpa using (((hasDerivAt_id' t).smul_const y).const_add x)
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hu)
  have he : (∫ t in Icc (0:ℝ) 1, g t ∂volume) = f (x+y)-f x := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable (0:ℝ) 1)
  have hp : (volume.restrict (Icc (0:ℝ) 1)).real univ = 1 := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc]
    simp
  have hh := sq_average (hc.integrableOn_Icc (a := 0) (b := 1))
    (hc.norm.pow 2).integrableOn_Icc (by rw [hp]; exact zero_lt_one)
  rw [he,hp,one_mul] at hh
  exact hh

lemma mean_shift {g : E → ℝ} (hg : Continuous g) (hi : Integrable g μ) (y : E) :
    Integrable (fun x => ∫ t in Icc (0:ℝ) 1, g (x+t • y) ∂volume) μ ∧
    (∫ x, ∫ t in Icc (0:ℝ) 1, g (x+t • y) ∂volume ∂μ) = ∫ x, g x ∂μ := by
  let F (z : E × ℝ) := g (z.1+z.2 • y)
  have hF : Continuous F := hg.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hh : Integrable F (μ.prod (volume.restrict (Icc 0 1))) :=
    shifted (ν := volume.restrict (Icc (0:ℝ) 1)) (h := fun t : ℝ => t • y) hi
      hF.aestronglyMeasurable
  refine ⟨hh.integral_prod_left,?_⟩
  change (∫ x, ∫ t in Icc (0:ℝ) 1, F (x,t) ∂volume ∂μ) = _
  rw [← integral_prod F hh,integral_prod_symm F hh]
  have he (t : ℝ) : (∫ x, F (x,t) ∂μ) = ∫ x, g x ∂μ := integral_add_right_eq_self g (t • y)
  simp_rw [he]
  rw [setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul]

lemma translate {f : E → 𝕜} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (y : E) :
    (∫ x, ‖f (x+y)-f x‖^2 ∂μ) ≤ ∫ x, ‖Sob.D y f x‖^2 ∂μ := by
  have hg : Continuous (fun x => ‖Sob.D y f x‖^2) := (Sob.continuous_D hf y).norm.pow _
  have hi : Integrable (fun x => ‖Sob.D y f x‖^2) μ := hg.integrable_of_hasCompactSupport
    ((Sob.support_D hc y).comp_left (g := fun z => ‖z‖^2) (by simp))
  obtain ⟨hm,he⟩ := mean_shift hg hi y
  refine le_trans ?_ he.le
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hm
    (Eventually.of_forall fun x => along hf x y)

#print axioms translate

end Prism.ShapeGap.Compactness
end


/-!
A concrete test vector carries a smooth representative. Its L² shift
modulus is estimated in terms of any prescribed real basis.
-/

noncomputable section
namespace Prism.ShapeGap.Compactness
open Set Filter MeasureTheory Metric FlatContainers
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure E} [μ.IsAddHaarMeasure] {d : ℕ}

variable {b : Module.Basis (Fin d) ℝ E} {U : Set E} {K : ℝ}

structure Witness (μ : Measure E) (b : Module.Basis (Fin d) ℝ E) (U : Set E)
    (u : Sob.Pair 𝕜 μ d) where
  f : E → 𝕜
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  keep : tsupport f ⊆ U
  wave : u.1 =ᵐ[μ] f
  grad : ∀ i, u.2 i =ᵐ[μ] Sob.D (b i) f

def Controls (b : Module.Basis (Fin d) ℝ E) (𝕜 : Type*) [RCLike 𝕜] (K : ℝ) :=
  ∀ (u : E →L[ℝ] 𝕜) (M : ℝ), 0 ≤ M → (∀ i, ‖u (b i)‖ ≤ M) → ‖u‖ ≤ K*M

namespace Witness
variable {u v : Sob.Pair 𝕜 μ d} (a : Witness μ b U u)

def sub (c : Witness μ b U v) : Witness μ b U (u-v) where
  f := a.f-c.f
  smooth := a.smooth.sub c.smooth
  compact := a.compact.sub c.compact
  keep := (tsupport_sub _ _).trans (union_subset a.keep c.keep)
  wave := (Lp.coeFn_sub _ _).trans (a.wave.sub c.wave)
  grad := by
    intro i
    change ⇑(u.2 i-v.2 i) =ᵐ[μ] Sob.D (b i) (a.f-c.f)
    refine (Lp.coeFn_sub _ _).trans (((a.grad i).sub (c.grad i)).trans ?_)
    filter_upwards with x
    rw [Pi.sub_apply,Sob.D,Sob.D,Sob.D,fderiv_sub
      (a.smooth.differentiable (by simp) x) (c.smooth.differentiable (by simp) x)]
    rfl

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma mass : (∫ x, ‖a.f x‖^2 ∂μ) = ‖u.1‖^2 := by
  rw [Sob.wave_norm]
  exact integral_congr_ae (a.wave.symm.mono (fun _ hx => congrArg (fun z => ‖z‖^2) hx))

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma finite : Integrable (fun x => ‖a.f x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm
    a.smooth.continuous.aestronglyMeasurable).mp ((Lp.memLp _).ae_eq a.wave)

def density (x : E) := ∑ i, ‖Sob.D (b i) a.f x‖^2

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma density_mass : Integrable a.density μ ∧ (∫ x, a.density x ∂μ) = ‖u.2‖^2 := by
  have hi (i : Fin d) : Integrable (fun x => ‖Sob.D (b i) a.f x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm
      (Sob.continuous_D a.smooth _).aestronglyMeasurable).mp
      ((Lp.memLp _).ae_eq (a.grad i))
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold density
  rw [integral_finsetSum _ (fun i _ => hi i),PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [Sob.wave_norm]
  exact integral_congr_ae ((a.grad i).symm.mono (fun _ hx => congrArg (fun z => ‖z‖^2) hx))

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma estimate (hK : Controls b 𝕜 K) (y x : E) :
    ‖Sob.D y a.f x‖^2 ≤ (K*‖y‖)^2*a.density x := by
  have hp : 0 ≤ a.density x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : ∀ i, ‖fderiv ℝ a.f x (b i)‖ ≤ Real.sqrt (a.density x) := by
    intro i
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖Sob.D (b i) a.f x‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have he := ((fderiv ℝ a.f x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (hK _ _ (Real.sqrt_nonneg _) hx) (norm_nonneg y))
  have hg := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hp] at hg
  rw [mul_pow]
  exact hg.trans_eq (by ring)

lemma shift (hK : Controls b 𝕜 K) (y : E) :
    (∫ x, ‖a.f (x+y)-a.f x‖^2 ∂μ) ≤ (K*‖y‖)^2 * ‖u.2‖^2 := by
  obtain ⟨hi,he⟩ := a.density_mass
  refine (translate a.smooth a.compact y).trans ?_
  rw [← he,← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul _) (Eventually.of_forall (a.estimate hK y))

end Witness

#print axioms Witness.shift

end Prism.ShapeGap.Compactness

