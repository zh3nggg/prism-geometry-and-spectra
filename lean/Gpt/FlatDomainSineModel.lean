import Gpt.FlatDomainSineTone
import Gpt.FlatDomainYangIBP

/-!
Derive the weak eigenvector identity from the interior differential
equation and the zero extension's membership in the form domain.
We only differentiate the global smooth formula inside test pairings.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Box
open Real MeasureTheory Set Filter Variational Sob Metric Envelope
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {p q : ℕ × ℕ} {m n j : ℕ} {k : Fin 2}


lemma pairing {v : H} {g : Point → ℂ} (hv : ⇑v =ᵐ[volume] g) (hs : tsupport g ⊆ square 1) :
    ⟪(wave p).val,v⟫_ℂ = ∫ z, field p z • g z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_ae p,hv] with z h1 h2
  rw [h1,h2,RCLike.inner_apply']
  by_cases hz : z ∈ square 1
  · rw [ext_on hz,Complex.conj_ofReal,Complex.real_smul]
  · have hg : z ∉ tsupport g := fun h => hz (hs h)
    simp [image_eq_zero_of_notMem_tsupport hg]

lemma move {f : Point → ℝ} {g : Point → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (k : Fin 2) :
    (∫ z, f z • D (axes k) g z) = -∫ z, D (axes k) f z • g z :=
  integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (((continuous_D hf _).smul hg.continuous).integrable_of_hasCompactSupport hc.smul_left)
    ((hf.continuous.smul (continuous_D hg _)).integrable_of_hasCompactSupport
      (support_D hc _).smul_left)
    ((hf.continuous.smul hg.continuous).integrable_of_hasCompactSupport hc.smul_left)
    (fun z _ => hf.differentiable (by simp) z)
    (fun z _ => hg.differentiable (by simp) z)

lemma twice {g : Point → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (k : Fin 2) :
    (∫ z, field p z • D (axes k) (D (axes k) g) z) =
      -((omega p k ^ 2:ℝ):ℂ) * ∫ z, field p z • g z := by
  have hd : ContDiff ℝ ∞ (D (axes k) g) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  rw [move (smooth p) hd (support_D hc _) k,move (d_smooth (smooth p) k) hg hc k,neg_neg]
  simp_rw [second,mul_smul]
  rw [integral_smul,Complex.real_smul,Complex.ofReal_neg]

lemma test_eq (p : ℕ × ℕ) {t : Pair ℂ (volume : Measure Point) 2}
    (ht : t ∈ test ℂ volume axes (square 1)) (k : Fin 2) :
    ⟪G (square 1) (wave p) k,t.2 k⟫_ℂ =
      ((omega p k ^ 2:ℝ):ℂ) * ⟪(wave p).val,t.1⟫_ℂ := by
  obtain ⟨g,hg,hc,hs,hu,hd⟩ := ht
  have hf : ContDiff ℝ ∞ (D (axes k) g) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hx : tsupport (D (axes k) g) ⊆ square 1 :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  obtain ⟨q,hq,hv,hh⟩ := test_of_smooth volume axes hf (support_D hc _) hx
  have hy : tsupport (D (axes k) (D (axes k) g)) ⊆ square 1 :=
    (tsupport_fderiv_apply_subset ℝ _).trans hx
  have he : t.2 k = q.1 := Lp.ext ((hd k).trans hv.symm)
  have he' : ⟪(wave p).val,q.2 k⟫_ℂ = -⟪G (square 1) (wave p) k,q.1⟫_ℂ :=
    skew_graph (grad_mem (wave p)) (test_le hq) k
  rw [pairing (hh k) hy,twice hg hc,neg_mul] at he'
  rw [he,pairing hu hs]
  exact (neg_inj.mp he').symm

theorem weak (p : ℕ × ℕ) (v : Domain (square 1)) :
    ⟪G (square 1) (wave p),G (square 1) v⟫_ℂ =
      (price p:ℂ) * ⟪(wave p).val,v.val⟫_ℂ := by
  have hl : Continuous (fun t : Pair ℂ (volume : Measure Point) 2 =>
      ⟪G (square 1) (wave p),t.2⟫_ℂ) :=
    continuous_const.inner continuous_snd
  have hr : Continuous (fun t : Pair ℂ (volume : Measure Point) 2 =>
      (price p:ℂ) * ⟪(wave p).val,t.1⟫_ℂ) :=
    continuous_const.mul (continuous_const.inner continuous_fst)
  apply closure_minimal (s := (test ℂ volume axes (square 1) : Set (Pair ℂ volume 2)))
    _ (isClosed_eq hl hr) (grad_mem v)
  intro t ht
  change ⟪G (square 1) (wave p),t.2⟫_ℂ = (price p:ℂ) * ⟪(wave p).val,t.1⟫_ℂ
  rw [PiLp.inner_apply,Fin.sum_univ_two,test_eq p ht,test_eq p ht,← add_mul,
    ← Complex.ofReal_add,cost_eq]

end FlatContainers.Plane.Dirichlet.Box
#print axioms FlatContainers.Plane.Dirichlet.Box.weak
end


/-!
The actual finite sine spaces on the square. Compute both Gram
matrices, then pass from individual waves to arbitrary complex
linear combinations in a single finite lattice set.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Box
open Real MeasureTheory Set Filter Variational Sob Metric Envelope
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {p q : ℕ × ℕ} {m n j : ℕ} {k : Fin 2}


lemma gram (hp : positive p) (hq : positive q) :
    ⟪(wave p).val,(wave q).val⟫_ℂ = if p = q then 1 else 0 := by
  have he : ⟪(wave p).val,(wave q).val⟫_ℂ =
      ((∫ z in square 1, field p z * field q z : ℝ):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal,← integral_indicator unit_square.opens.measurableSet]
    apply integral_congr_ae
    filter_upwards [wave_ae p,wave_ae q] with z h1 h2
    rw [h1,h2,RCLike.inner_apply',Complex.conj_ofReal]
    by_cases hz : z ∈ square 1
    · rw [indicator_of_mem hz,ext_on hz,ext_on hz,Complex.ofReal_mul]
    · simp [indicator_of_notMem hz,ext_off hz]
  rw [he,planar_orth hp hq]
  split <;> simp

lemma diagonal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (v : Fin j → F) (a : Fin j → ℝ)
    (h : ∀ i l, ⟪v i,v l⟫_ℂ = if i = l then (a i:ℂ) else 0) (x : Coeff j) :
    ‖∑ i, x i • v i‖^2 = ∑ i, a i*‖x i‖^2 := by
  apply Complex.ofReal_injective
  have hi (w : F) : ⟪w,w⟫_ℂ = (‖w‖:ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
  rw [Complex.ofReal_pow,← hi,sum_inner,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [inner_smul_left,inner_smul_right,h,ite_eq_left rfl,← mul_assoc,Complex.conj_mul',
      Complex.ofReal_mul,Complex.ofReal_pow,mul_comm]
  · intro l _ hl
    rw [inner_smul_left,inner_smul_right,h,ite_eq_right (Ne.symm hl),mul_zero,mul_zero]

lemma lattice (j : ℕ) (i : Fin (modes j).card) : positive (mode j i) := by
  have h : mode j i ∈ modes j := ((modes j).equivFin.symm i).property
  exact ⟨(mem_modes.mp h).1,(mem_modes.mp h).2.1⟩

lemma distinct (j : ℕ) : Function.Injective (mode j) := by
  intro i l h
  exact (modes j).equivFin.symm.injective (Subtype.ext h)

def basis (j : ℕ) (i : Fin (modes j).card) := wave (mode j i)

lemma basis_gram (j : ℕ) (i l : Fin (modes j).card) :
    ⟪(basis j i).val,(basis j l).val⟫_ℂ = if i = l then 1 else 0 := by
  rw [basis,basis,gram (lattice j i) (lattice j l)]
  simp only [(distinct j).eq_iff]

lemma basis_form (j : ℕ) (i l : Fin (modes j).card) :
    ⟪G (square 1) (basis j i),G (square 1) (basis j l)⟫_ℂ =
      if i = l then (energy j i:ℂ) else 0 := by
  have h := weak (mode j i) (basis j l)
  change ⟪G (square 1) (basis j i),G (square 1) (basis j l)⟫_ℂ =
      (energy j i:ℂ) * ⟪(basis j i).val,(basis j l).val⟫_ℂ at h
  rw [h,basis_gram]
  split <;> simp

theorem ortho (j : ℕ) (x : Coeff (modes j).card) : ‖combine (basis j) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(Domain (square 1)).subtype (∑ i, x i • basis j i)‖^2 = _
  rw [map_sum,EuclideanSpace.norm_sq_eq]
  simp only [map_smul]
  have h := diagonal (fun i => (basis j i).val) (fun _ => 1)
    (fun i l => by rw [basis_gram,Complex.ofReal_one]) x
  simpa only [one_mul] using! h

theorem form_diag (j : ℕ) (x : Coeff (modes j).card) :
    ‖G (square 1) (combine (basis j) x)‖^2 = ∑ i, energy j i*‖x i‖^2 := by
  change ‖G (square 1) (∑ i, x i • basis j i)‖^2 = _
  rw [map_sum]
  simp only [map_smul]
  exact diagonal (fun i => G (square 1) (basis j i)) (energy j) (basis_form j) x

end FlatContainers.Plane.Dirichlet.Box

namespace FlatContainers.Plane.Dirichlet
open Variational

def sine : (canonical compactness first).Sine H K where
  T := form (square 1)
  levels := fun _ _ => rfl
  R := fun j => combine (Box.basis j)
  ortho := Box.ortho
  diagonal := Box.form_diag

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.Box.gram
#print axioms FlatContainers.Plane.Dirichlet.Box.ortho
#print axioms FlatContainers.Plane.Dirichlet.Box.form_diag
#print axioms FlatContainers.Plane.Dirichlet.sine
end
