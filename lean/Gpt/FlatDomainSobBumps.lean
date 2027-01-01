import Gpt.FlatDomainSobPrice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Test functions interpolating arbitrary prescribed data at finitely many
distinct interior points. Every finite rank is therefore available, even
on an unbounded or disconnected open set.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter Variational Metric
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {d j : ℕ} {e : Fin d → E} {U : Set E} {x : E}

omit [FiniteDimensional ℝ E] in
lemma test_of_smooth {𝕜 : Type*} [RCLike 𝕜] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : Fin d → E) {f : E → 𝕜} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) :
    ∃ p ∈ test 𝕜 μ e U, p.1 =ᵐ[μ] f ∧ ∀ i, p.2 i =ᵐ[μ] D (e i) f := by
  have hm : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport hc
  have hd (i : Fin d) : MemLp (D (e i) f) 2 μ :=
    (continuous_D hf _).memLp_of_hasCompactSupport (support_D hc _)
  let g : Grad 𝕜 μ d := WithLp.toLp 2 (fun i => (hd i).toLp _)
  exact ⟨(hm.toLp f,g),⟨f,hf,hc,hs,hm.coeFn_toLp,fun i => (hd i).coeFn_toLp⟩,
    hm.coeFn_toLp,fun i => (hd i).coeFn_toLp⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma bump (hu : IsOpen U) (t : Fin j → E) (ht : Function.Injective t)
    (ht' : ∀ i, t i ∈ U) (i : Fin j) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ k, f (t k) = if i = k then 1 else 0 := by
  let V := t '' {k | i ≠ k}
  have hv : V.Finite := (Set.toFinite _).image _
  have hn : U \ V ∈ 𝓝 (t i) := by
    refine inter_mem (hu.mem_nhds (ht' i)) (hv.isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨k,hk,h⟩
    exact hk (ht h).symm
  obtain ⟨g,hs,hc,hg,_,h₁⟩ := exists_contDiff_tsupport_subset (n := ⊤) hn
  let f (z : E) := g z • (1:ℂ)
  have he : tsupport f ⊆ tsupport g := tsupport_smul_subset_left g (fun _ => (1:ℂ))
  refine ⟨f,hg.smul contDiff_const,hc.of_isClosed_subset (isClosed_tsupport _) he,
    he.trans (hs.trans sdiff_subset),?_⟩
  intro k
  by_cases hik : i = k
  · subst k
    simp [f,h₁]
  · have hh : t k ∉ tsupport g := fun hz => (hs hz).2 ⟨k,hik,rfl⟩
    simp [f,image_eq_zero_of_notMem_tsupport hh,hik]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [μ.IsAddHaarMeasure] in
lemma eval_combine {T : Submodule ℂ (Wave ℂ μ)} {f : Fin j → E → ℂ}
    (v : Fin j → T) (hv : ∀ i, (v i).val =ᵐ[μ] f i) (x : Coeff j) :
    (combine v x).val =ᵐ[μ] fun z => ∑ i, x i * f i z := by
  have hs : (combine v x).val = ∑ i, x i • (v i).val := by
    change T.subtype (∑ i, x i • v i) = _
    rw [map_sum]
    simp only [map_smul,Submodule.subtype_apply]
  rw [hs]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h (i : Fin j) : ∀ᵐ z ∂μ, (x i • (v i).val : Wave ℂ μ) z = x i * f i z := by
    filter_upwards [Lp.coeFn_smul (x i) (v i).val,hv i] with z hz he
    rw [hz,Pi.smul_apply,he,smul_eq_mul]
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact Finset.sum_congr rfl fun i _ => hz i

lemma injection [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E)
    (hu : IsOpen U) (hn : U.Nonempty) (j : ℕ) :
    ∃ R : Coeff j →ₗ[ℂ] (full μ e U).domain, Function.Injective R := by
  have hinf : U.Infinite := fun h => (hu.measure_pos μ hn).ne' (h.measure_zero μ)
  let t (i : Fin j) : E := hinf.natEmbedding U i.val
  have ht : Function.Injective t := fun _ _ h => Fin.ext
    ((hinf.natEmbedding U).injective (Subtype.ext h))
  have ht' (i : Fin j) : t i ∈ U := (hinf.natEmbedding U i.val).property
  choose f hf hc hs he using bump hu t ht ht'
  have hex (i : Fin j) : ∃ v : (full μ e U).domain, v.val =ᵐ[μ] f i := by
    obtain ⟨p,hp,hf',_⟩ := test_of_smooth μ e (hf i) (hc i) (hs i)
    exact ⟨⟨p.1,dom_iff.mpr ⟨p.2,test_le hp⟩⟩,hf'⟩
  choose v hv using hex
  refine ⟨combine v,?_⟩
  intro x y heq
  have hb (x : Coeff j) : Continuous (fun z => ∑ i, x i * f i z) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hf i).continuous)
  have ha := eval_combine v hv x
  rw [heq] at ha
  have hc' := Measure.eq_of_ae_eq (ha.symm.trans (eval_combine v hv y)) (hb x) (hb y)
  ext i : 1
  have hh := congrFun hc' (t i)
  simpa only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hh

end FlatContainers.Sob
