import Gpt.FlatDomainCount
import Gpt.FlatDomainWidth

/-!
The planar open-set part of Corollary D. Diameters are Euclidean,
and the connected components are those of the given minimizing set.
-/
noncomputable section
namespace FlatContainers.Plane.Spectrum
open Real MeasureTheory Set
open scoped ENNReal Pointwise

variable {U X : Region} {n : ℕ} {S : Spectrum} {E : ℝ}
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def Size (U : Region) (n : ℕ) (E : ℝ) : Prop :=
  ∃ F : Finset Region, (F : Set Region) = components U ∧ F.card ≤ n ∧
    (∑ X ∈ F, diameter X) ≤ Real.sqrt (247*area U*E/396)

theorem Minimal.component (h : S.Minimal n U) (data : S.Inputs H K)
    (iso : S.Isotropic) (hu : Body U) (hn : 1 ≤ n) (hx : X ∈ components U) :
    diameter X ≤ area X*Real.sqrt (Slices.price (S.value U n)) := by
  obtain ⟨hd,he⟩ := Component.split (Component.subset hx)
  exact h.part_diameter data iso hu hn (Component.body hu.toRegular hx)
    (Component.rest hu.toRegular hx) hd he (Component.connected hx)

theorem Minimal.size (h : S.Minimal n U) (data : S.Inputs H K)
    (iso : S.Isotropic) (hu : Body U) (hn : 1 ≤ n)
    (hw : area U * S.value U n ≤ E) : Size U n E := by
  classical
  let F := (h.components_finite hu hn).toFinset
  have he : (F : Set Region) = components U := Set.Finite.coe_toFinset _
  have hf (X : Region) (hx : X ∈ F) : X ∈ components U := by
    rw [← he]; exact hx
  refine ⟨F,he,h.finite_bound hu hn F hf,?_⟩
  have hs := (Component.sums S hu.toRegular F hf hu.toRegular Subset.rfl
    (fun X hx => Component.subset (hf X hx)) 0).2
  refine (Finset.sum_le_sum (fun X hx => h.component data iso hu hn (hf X hx))).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans ?_
  have h₀ := hu.pos
  have hp := S.positive hu hn
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by unfold Slices.price; positivity)]
  unfold Slices.price
  linarith only [mul_le_mul_of_nonneg_left hw h₀.le]

theorem Minimal.universal_size (h : S.Minimal n U) (data : S.Inputs H K)
    (iso : S.Isotropic) (core : S.Core H K) (sine : S.Sine H K)
    (hu : Body U) (hn : 1 ≤ n) : Size U n (75*(n:ℝ)) :=
  h.size data iso hu hn (h.cap core sine hu hn).le

end FlatContainers.Plane.Spectrum

#print axioms FlatContainers.Plane.Spectrum.Minimal.components_finite
#print axioms FlatContainers.Plane.Spectrum.Minimal.component
#print axioms FlatContainers.Plane.Spectrum.Minimal.size
#print axioms FlatContainers.Plane.Spectrum.Minimal.universal_size
