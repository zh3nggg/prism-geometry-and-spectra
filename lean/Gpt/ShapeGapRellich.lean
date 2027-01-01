import Gpt.ShapeGapBlur
import Gpt.ShapeGapSelect
import Gpt.FlatDomainSobRellich

/-!
The Rellich theorem on arbitrary sets of finite Haar measure. Neither
boundedness nor boundary regularity is assumed. The real directions
are any linear basis. The scalar field may be real or complex.
-/

noncomputable section
namespace Prism.ShapeGap.Compactness
open Set Filter MeasureTheory Metric FlatContainers
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure E} [μ.IsAddHaarMeasure] {d : ℕ}

section
variable {X : Type*} [MetricSpace X]

lemma criterion {u : ℕ → X} {R : ℕ → ℝ} {a : ℕ → ℕ × ℕ → ℝ}
    (hr : Tendsto R atTop (𝓝 0)) (ha : ∀ j, Tendsto (a j) atTop (𝓝 0))
    (h : ∀ j p, dist (u p.1) (u p.2)^2 ≤ R j+a j p) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht : 0 < ε^2/2 := by positivity
  obtain ⟨j,hj⟩ := (hr.eventually (gt_mem_nhds ht)).exists
  obtain ⟨P,hP⟩ := eventually_atTop.1 ((ha j).eventually (gt_mem_nhds ht))
  refine ⟨max P.1 P.2,?_⟩
  intro m hm n hn
  have hp := hP (m,n) ⟨le_trans (le_max_left _ _) hm,le_trans (le_max_right _ _) hn⟩
  have hs : dist (u m) (u n)^2 < ε^2 := by linarith only [h j (m,n),hj,hp]
  exact lt_of_not_ge (fun hn => hs.not_ge (pow_le_pow_left₀ hε.le hn _))

end

def width (j : ℕ) := 1/((j:ℝ)+1)

lemma width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
lemma width_zero : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

variable {b : Module.Basis (Fin d) ℝ E} {U : Set E} {K M : ℝ}

theorem smooth_rellich {u : ℕ → Sob.Pair 𝕜 μ d} (a : ∀ m, Witness μ b U (u m))
    (hU : μ U ≠ ⊤) (hf : ∀ m, ‖(u m).1‖ ≤ M) (hg : ∀ m, ‖(u m).2‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun m => (u (φ m)).1) := by
  obtain ⟨K,_,hk⟩ := b.exists_opNorm_le (F := 𝕜)
  have hc : Controls b 𝕜 K := fun _ _ => hk
  let F (m j : ℕ) := (a m).blur (width j)
  let B (j : ℕ) := Real.sqrt (window μ (width j)*M^2)
  let L (j : ℕ) := Real.sqrt (window μ (width j)*K^2*M^2)
  have hb (m j) (x : E) : ‖F m j x‖ ≤ B j := (a m).blur_bound (hf m) (width_pos j) x
  have hl (m j) (x y : E) : dist (F m j x) (F m j y) ≤ L j*dist x y :=
    (a m).blur_lip hc (hg m) (width_pos j) x y
  obtain ⟨φ,hφ,hp⟩ := extract (F := F) (B := B) (fun m j x => by
    rw [dist_zero_right]; exact hb m j x) hl
  refine ⟨φ,hφ,?_⟩
  let R (j : ℕ) := 2*(K*width j)^2*(M+M)^2
  let T (j : ℕ) (p : ℕ × ℕ) := (2/(window μ (width j))^2) *
    ∫ x in U, ‖F (φ p.1) j x - F (φ p.2) j x‖^2 ∂μ
  have hr : Tendsto R atTop (𝓝 0) := by
    simpa [R] using (((width_zero.const_mul K).pow 2).const_mul (2:ℝ)).mul_const ((M+M)^2)
  have ht (j) : Tendsto (T j) atTop (𝓝 0) := by
    let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hU
    have hh := finite_window (ν := μ.restrict U) (B := B j) (F := fun m => F (φ m) j)
      (fun m => (a (φ m)).blur_meas hc (width_pos j)) (fun m => hb (φ m) j) (hp j)
    simpa [T] using hh.const_mul (2/(window μ (width j))^2)
  apply criterion hr ht
  intro j p
  let m := φ p.1
  let n := φ p.2
  have hh := ((a m).sub (a n)).compare hU hc (width_pos j)
  simp_rw [Witness.blur_sub] at hh
  have he : ‖(u m-u n).2‖ ≤ M+M :=
    (norm_sub_le _ _).trans (add_le_add (hg m) (hg n))
  rw [dist_eq_norm]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) he _) (by positivity)) le_rfl)

lemma approximate (u : Sob.H10 𝕜 μ (fun i => b i) U) (j : ℕ) :
    ∃ v : Sob.Pair 𝕜 μ d, Nonempty (Witness μ b U v) ∧
      dist u.val v.1 < width j ∧
      dist (Sob.grad 𝕜 μ (fun i => b i) U u) v.2 < width j := by
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp
    (show (u.val,Sob.grad 𝕜 μ (fun i => b i) U u) ∈
      closure (Sob.test 𝕜 μ (fun i => b i) U : Set (Sob.Pair 𝕜 μ d)) from Sob.grad_mem u)
    (width j) (width_pos j)
  obtain ⟨f,hs,hc,ht,hv,hg⟩ := hv
  rw [Prod.dist_eq,max_lt_iff] at hd
  exact ⟨v,⟨⟨f,hs,hc,ht,hv,hg⟩⟩,hd⟩

theorem rellich (𝕜 : Type*) [RCLike 𝕜] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis (Fin d) ℝ E) {U : Set E} (hU : μ U ≠ ⊤) :
    Sob.Rellich 𝕜 μ (fun i => b i) U := by
  intro u C hf hg
  choose v hw he using fun j => approximate (u j) j
  let M := Real.sqrt C+2
  have h1 (j) : width j ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (show (1:ℝ) ≤ (j:ℝ)+1 by simp) |>.trans (by norm_num)
  have hf' (j) : ‖(v j).1‖ ≤ M := by
    unfold M
    have h := abs_norm_sub_norm_le ((u j).val) (v j).1
    rw [← dist_eq_norm] at h
    linarith only [neg_le_abs (‖(u j).val‖ - ‖(v j).1‖),h,(he j).1,h1 j,hf j,Real.sqrt_nonneg C]
  have hg' (j) : ‖(v j).2‖ ≤ M := by
    unfold M
    have hu := Real.le_sqrt_of_sq_le (hg j)
    have h := abs_norm_sub_norm_le (Sob.grad 𝕜 μ (fun i => b i) U (u j)) (v j).2
    rw [← dist_eq_norm] at h
    linarith only [neg_le_abs (‖Sob.grad 𝕜 μ (fun i => b i) U (u j)‖ - ‖(v j).2‖),
      h,(he j).2,h1 j,hu]
  obtain ⟨φ,hφ,hc⟩ := smooth_rellich (fun j => (hw j).some) hU hf' hg'
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨φ,hφ,?_⟩
  have ht : Tendsto (fun m => (u (φ m)).val) atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim := (width_zero.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hp)
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => dist_nonneg) (fun j => (dist_triangle _ (v (φ j)).1 _).trans
        (add_le_add (he (φ j)).1.le le_rfl))
  exact ht.cauchySeq

#print axioms smooth_rellich
#print axioms rellich

end Prism.ShapeGap.Compactness

