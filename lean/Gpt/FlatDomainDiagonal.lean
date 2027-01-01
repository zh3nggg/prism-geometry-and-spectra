import Prism.ContainerProof
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The initial trial space is explicitly ℂʲ in its orthonormal coordinates.
The centered operator bound follows directly from the eigenvalue list.
-/
noncomputable section
namespace FlatContainers.Variational
open Real
open scoped InnerProductSpace

abbrev Coeff (j : ℕ) := EuclideanSpace ℂ (Fin j)

variable {j : ℕ} {a : Fin j → ℝ} {μ : ℝ}

def diag (a : Fin j → ℝ) (x : Coeff j) : Coeff j :=
  WithLp.toLp 2 (fun i => (a i : ℂ)*x i)

lemma diag_bound (hμ : 0 ≤ μ) (ha : ∀ i, |a i| ≤ μ) (x : Coeff j) :
    ‖diag a x‖ ≤ μ * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hμ (norm_nonneg _)),
    mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖(a i:ℂ)*x i‖ ^ 2 ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha i) _) (sq_nonneg _)

lemma ordinary (hμ : 0 ≤ μ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) (x : Coeff j) :
    ‖diag a x‖ ≤ μ * ‖x‖ :=
  diag_bound hμ (fun i => (abs_of_nonneg (ha i).1).le.trans (ha i).2) x

lemma shift (a : Fin j → ℝ) (c : ℝ) (x : Coeff j) :
    diag a x - (c:ℂ) • x = diag (fun i => a i - c) x := by
  ext i
  change (a i:ℂ)*x i - (c:ℂ)*x i = ((a i - c:ℝ):ℂ)*x i
  rw [Complex.ofReal_sub,sub_mul]

lemma centered (hμ : 0 ≤ μ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) (x : Coeff j) :
    ‖diag a x - ((μ/2:ℝ):ℂ) • x‖ ≤ (μ/2)*‖x‖ := by
  rw [shift]
  apply diag_bound (by positivity)
  intro i
  rw [abs_le]
  constructor <;> linarith only [(ha i).1,(ha i).2]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma schwarz (x y : H) :
    (⟪x,y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm x y)

lemma first_order (hμ : 0 ≤ μ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) (x : Coeff j) :
    (⟪diag a x,x⟫_ℂ).re ≤ μ*‖x‖^2 := by
  refine (schwarz _ _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ordinary hμ ha x) (norm_nonneg _)

lemma centered_inner (hμ : 0 ≤ μ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ)
    (J : Coeff j →ₗᵢ[ℂ] H) (x : Coeff j) (y : H) (hx : ‖x‖ = 1) :
    (⟪J (diag a x),y⟫_ℂ).re ≤ μ*((⟪J x,y⟫_ℂ).re + ‖y‖)/2 := by
  have hh := schwarz (J (diag a x - ((μ/2:ℝ):ℂ) • x)) y
  rw [J.norm_map, J.map_sub,J.map_smul,inner_sub_left,inner_smul_left,
    Complex.conj_ofReal,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hh
  have hc := centered hμ ha x
  rw [hx,mul_one] at hc
  linarith only [hh,mul_le_mul_of_nonneg_right hc (norm_nonneg y)]

lemma op_square (T : Coeff j →L[ℂ] H) (x : Coeff j) :
    ‖T x‖^2 ≤ ‖T‖^2*‖x‖^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2

lemma op_upper (T : Coeff j →L[ℂ] H) {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ x, ‖T x‖^2 ≤ M*‖x‖^2) : ‖T‖^2 ≤ M := by
  rw [← Real.le_sqrt (norm_nonneg _) hm]
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hm]
  exact hu x

lemma weighted_inner (hμ : 0 ≤ μ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ)
    (T : Coeff j →L[ℂ] H) (x : Coeff j) :
    (⟪T (diag a x),T x⟫_ℂ).re ≤ μ*‖T‖^2*‖x‖^2 := by
  refine (schwarz _ _).trans ?_
  have hd := (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (ordinary hμ ha x) (norm_nonneg _))
  refine (mul_le_mul hd (T.le_opNorm x) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end FlatContainers.Variational
