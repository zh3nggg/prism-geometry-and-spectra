import Gpt.FlatDomainSobDomain

/-!
Scalar data for a multiplier. The smooth approximating functions vanish
on a neighbourhood of the removed part of U, up to their values on
the complement of U. No domain assertion about an L² product is part
of these data.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {d : ℕ} {μ : Measure E} {e : Fin d → E} {U V : Set E}
    {φ : E → ℝ} {ψ : Fin d → E → ℝ}

structure Scheme (μ : Measure E) (e : Fin d → E) (U V : Set E)
    (φ : E → ℝ) (ψ : Fin d → E → ℝ) where
  F : ℕ → E → ℝ
  C : ℝ
  nonneg : 0 ≤ C
  smooth : ∀ m, ContDiff ℝ ∞ (F m)
  keep : ∀ m, U ∩ tsupport (F m) ⊆ V
  bound : ∀ m x, |F m x| ≤ C
  slope : ∀ m i x, |D (e i) (F m) x| ≤ C
  value : ∀ᵐ x ∂μ, Tendsto (fun m => F m x) atTop (𝓝 (φ x))
  derivative : ∀ i, ∀ᵐ x ∂μ, Tendsto (fun m => D (e i) (F m) x) atTop (𝓝 (ψ i x))

def fixed (μ : Measure E) (e : Fin d → E) {C : ℝ} (hc : 0 ≤ C)
    (hf : ContDiff ℝ ∞ φ) (hk : U ∩ tsupport φ ⊆ V)
    (hb : ∀ x, |φ x| ≤ C) (hg : ∀ i x, |D (e i) φ x| ≤ C) :
    Scheme μ e U V φ (fun i => D (e i) φ) where
  F := fun _ => φ
  C := C
  nonneg := hc
  smooth := fun _ => hf
  keep := fun _ => hk
  bound := fun _ => hb
  slope := fun _ => hg
  value := Eventually.of_forall fun _ => tendsto_const_nhds
  derivative := fun _ => Eventually.of_forall fun _ => tendsto_const_nhds

end FlatContainers.Sob
