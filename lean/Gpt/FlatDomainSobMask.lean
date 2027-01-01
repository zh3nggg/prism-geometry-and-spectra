import Gpt.FlatDomainSobLipschitz
import Gpt.FlatDomainSobEta

/-!
When a nonnegative Lipschitz function and its restriction by zero to
a piece are both Lipschitz, their gradients agree on that piece almost
everywhere. Off the piece the restricted gradient is zero. No regularity
of the boundary of the piece is needed.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter Sections Sections.Family Variational Real
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {d : ℕ} {e : Fin d → E} {U V A : Set E}

namespace PositiveLip

lemma derivative (h : PositiveLip φ) (k : PositiveLip (A.indicator φ))
    (μ : Measure E) [μ.IsAddHaarMeasure] (v : E) :
    D v (A.indicator φ) =ᵐ[μ] A.indicator (D v φ) := by
  obtain ⟨L,hL⟩ := h.1
  obtain ⟨K,hK⟩ := k.1
  filter_upwards [hL.ae_differentiableAt (μ := μ),hK.ae_differentiableAt (μ := μ)]
    with x hx hy
  by_cases ha : x ∈ A
  · have hm : IsLocalMin (φ - A.indicator φ) x := by
      refine Eventually.of_forall fun y => ?_
      rw [Pi.sub_apply,Pi.sub_apply,indicator_of_mem ha,sub_self]
      by_cases hb : y ∈ A
      · rw [indicator_of_mem hb,sub_self]
      · rw [indicator_of_notMem hb,sub_zero]
        exact h.2.1 _
    have hz := hm.fderiv_eq_zero
    rw [fderiv_sub hx hy,sub_eq_zero] at hz
    rw [indicator_of_mem ha,D,D,hz]
  · have hm : IsLocalMin (A.indicator φ) x :=
      Eventually.of_forall fun y => (indicator_of_notMem ha φ).le.trans (k.2.1 y)
    rw [indicator_of_notMem ha,D,hm.fderiv_eq_zero]
    rfl

theorem scalar (h : PositiveLip φ) (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E)
    (hv : U ∩ {x | 0 < φ x} ⊆ V) :
    Nonempty (Scheme μ e U V φ (fun i => D (e i) φ)) := by
  obtain ⟨⟨L,hl⟩,hp,C,hb⟩ := h
  exact Mollify.exists_scheme μ e hl hp hb hv

theorem restrict (h : PositiveLip φ) (k : PositiveLip (A.indicator φ))
    (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E)
    (hv : U ∩ {x | 0 < A.indicator φ x} ⊆ V) :
    Nonempty (Scheme μ e U V (A.indicator φ) (fun i => A.indicator (D (e i) φ))) := by
  obtain ⟨s⟩ := k.scalar μ e hv
  refine ⟨⟨s.F,s.C,s.nonneg,s.smooth,s.keep,s.bound,s.slope,s.value,?_⟩⟩
  intro i
  filter_upwards [s.derivative i,h.derivative k μ (e i)] with x hx he
  rw [← he]
  exact hx

end PositiveLip
end FlatContainers.Sob
