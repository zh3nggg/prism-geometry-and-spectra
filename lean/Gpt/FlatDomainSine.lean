import Gpt.FlatDomainForm
import Gpt.FlatDomainSpectrum

/-!
Reference square by actual linear trial spaces indexed by the lattice
modes of the scalar packet. Only the two orthogonality identities for
finite sine expansions and the variational interpretation are used.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set Variational Envelope
open scoped ENNReal Pointwise

lemma volume_square : volume (square 1) = 1 := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Ioo 0 1 ×ˢ Ioo 0 1) = 1
  simp [Measure.prod_prod,Real.volume_Ioo]

lemma unit_square : UnitArea (square 1) := by
  refine ⟨⟨⟨isOpen_Ioo.prod isOpen_Ioo,by rw [volume_square]; norm_num⟩,
    ⟨(1/2,1/2),?_⟩⟩,?_⟩
  · norm_num [square]
  · simp [area,measureReal_def,volume_square]

def mode (j : ℕ) (i : Fin (modes j).card) : ℕ × ℕ := ((modes j).equivFin.symm i).val

def energy (j : ℕ) (i : Fin (modes j).card) :=
  π^2 * (((mode j i).1:ℝ)^2 + ((mode j i).2:ℝ)^2)

lemma mode_price (j : ℕ) (i : Fin (modes j).card) :
    energy j i ≤ π^2*(5*(j:ℝ)/2) := by
  have hm : mode j i ∈ modes j := ((modes j).equivFin.symm i).property
  have hh : 2*(((mode j i).1:ℝ)^2 + ((mode j i).2:ℝ)^2) ≤ 5*(j:ℝ) := by
    exact_mod_cast (mem_modes.mp hm).2.2
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (sq_nonneg _)

namespace Spectrum

structure Sine (S : Spectrum) (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  T : Form H K
  levels : ∀ i, 1 ≤ i → T.level i = S.value (square 1) i
  R : ∀ j, Coeff (modes j).card →ₗ[ℂ] T.domain
  ortho : ∀ j x, ‖R j x‖ = ‖x‖
  diagonal : ∀ j x, ‖T.gradient (R j x)‖^2 = ∑ i, energy j i*‖x i‖^2

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {j : ℕ} {S : Spectrum}

lemma Sine.reference (d : S.Sine H K) (hj : 1 ≤ j) :
    S.value (square 1) j < 25*j := by
  have hcard := square_count j
  refine lt_of_le_of_lt (S.mono unit_square.toBody hj hcard) ?_
  rw [← d.levels _ (hj.trans hcard)]
  refine lt_of_le_of_lt ?_ (square_scalar hj)
  apply d.T.minmax
  refine ⟨by positivity, d.R j,?_,?_⟩
  · intro x y he
    have hh := d.ortho j (x-y)
    rw [map_sub,he,sub_self,norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp hh.symm)
  · intro x
    rw [d.diagonal,d.ortho,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (mode_price j i) (sq_nonneg _))

end Spectrum
end FlatContainers.Plane
