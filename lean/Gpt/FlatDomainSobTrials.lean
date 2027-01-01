import Gpt.FlatDomainSobBumps

/-!
Existence of admissible trial spaces of every finite rank on a nonempty
open set, with a compact smooth common carrier at slightly higher price.
-/
noncomputable section
namespace FlatContainers.Variational.Form
open Metric Set

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {j : ℕ}

lemma admits (T : Form H K) (R : Coeff j →ₗ[ℂ] T.domain) (hr : Function.Injective R) :
    (T.admissible j).Nonempty := by
  let A := T.gradient.comp R
  let S := Metric.sphere (0 : Coeff j) 1
  have hp (x : Coeff j) (hx : x ∈ S) : 0 < ‖R x‖^2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    intro hz
    have hh := hr (hz.trans (map_zero R).symm)
    simp [S,hh] at hx
  have hc : ContinuousOn (fun x => ‖A x‖^2/‖R x‖^2) S :=
    (A.continuous_of_finiteDimensional.norm.pow 2).continuousOn.div
      (R.continuous_of_finiteDimensional.norm.pow 2).continuousOn (fun x hx => (hp x hx).ne')
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Coeff j) 1).exists_bound_of_continuousOn hc
  refine ⟨max C 0,(T.sphere R (le_max_right _ _) ?_).2.2.1⟩
  intro x hx
  have hs : x ∈ S := by simpa [S,mem_sphere] using hx
  refine ⟨hp x hs,(div_le_iff₀ (hp x hs)).mp ?_⟩
  have hh := hC x hs
  rw [Real.norm_eq_abs] at hh
  exact ((le_abs_self _).trans hh).trans (le_max_left _ _)

end FlatContainers.Variational.Form

namespace FlatContainers.Sob
open MeasureTheory Set Filter Variational
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {d : ℕ} {U : Set E}

theorem finite_trials (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E)
    (hu : IsOpen U) (hn : U.Nonempty) (j : ℕ) :
    ((full μ e U).admissible j).Nonempty := by
  obtain ⟨R,hr⟩ := injection μ e hu hn j
  exact (full μ e U).admits R hr

theorem compact_trials (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E)
    (hu : IsOpen U) (hn : U.Nonempty) (j : ℕ) :
    (prices μ e U j).Nonempty := by
  obtain ⟨a,ha⟩ := finite_trials μ e hu hn j
  exact ⟨a+1,to_smooth ha (by linarith)⟩

end FlatContainers.Sob
#print axioms FlatContainers.Sob.unique
#print axioms FlatContainers.Sob.support
#print axioms FlatContainers.Sob.grad_restrict
#print axioms FlatContainers.Sob.core_law
#print axioms FlatContainers.Sob.compact_trials
