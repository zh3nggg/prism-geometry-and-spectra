import Gpt.FlatDomainSobEta

/-!
The reciprocal chart may have jumps at the seam. Off the null fibres
of knots and midpoints, the distance is locally a translate of the
chart or of its negative. Both have the same squared directional
derivatives.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter Sections Sections.Family Variational Real
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} {r : E → ℝ} {d N : ℕ} {e : Fin d → E} {f : Family}
    {B : ℝ} {p : Partition B N} {i : ℕ}

structure Reciprocal (μ : Measure E) (e : Fin d → E) (f : Family) (r : E → ℝ)
    extends Circle f.B r where
  diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ r x
  fibres : ∀ z, ∀ᵐ x ∂μ, r x ≠ z
  speed : ∀ᵐ x ∂μ, ∑ i, D (e i) r x ^ 2 = (f.u (r x)^2)⁻¹

lemma side {s : ℝ} (hi : i < N) (hs : s ∈ Ioo (p.edge i) (p.edge (i+1)))
    (hn : s ≠ (p.edge i + p.edge (i+1))/2) :
    (p.δ =ᶠ[𝓝 s] fun v => v-p.edge i) ∨ (p.δ =ᶠ[𝓝 s] fun v => p.edge (i+1)-v) := by
  rcases lt_or_gt_of_ne hn with hl|hr
  · left
    filter_upwards [isOpen_Ioo.mem_nhds hs,gt_mem_nhds hl] with y hy hh
    rw [p.delta_on hi (Ioo_subset_Ioc_self hy),min_eq_left (by linarith only [hh])]
  · right
    filter_upwards [isOpen_Ioo.mem_nhds hs,lt_mem_nhds hr] with y hy hh
    rw [p.delta_on hi (Ioo_subset_Ioc_self hy),min_eq_right (by linarith only [hh])]

namespace Reciprocal
variable (c : Reciprocal μ e f r)
include c

theorem delta (p : Partition f.B N) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (p.δ ∘ r) x ∧
      ∑ i, D (e i) (p.δ ∘ r) x ^ 2 = (f.u (r x)^2)⁻¹ := by
  filter_upwards [c.diff,c.speed,c.fibres 0,
    ae_all_iff.mpr (fun i : ℕ => c.fibres (p.edge i)),
    ae_all_iff.mpr (fun i : ℕ => c.fibres ((p.edge i + p.edge (i+1))/2))]
    with x hx hsp hzero hed hmid
  obtain ⟨i,hi,hs⟩ := p.cover ⟨lt_of_le_of_ne (c.range x).1 hzero.symm,(c.range x).2⟩
  have hh : r x ∈ Ioo (p.edge i) (p.edge (i+1)) :=
    ⟨hs.1,lt_of_le_of_ne hs.2 (hed _)⟩
  rcases side hi hh (hmid i) with h|h
  · have he : p.δ ∘ r =ᶠ[𝓝 x] fun y => r y - p.edge i :=
      h.comp_tendsto hx.continuousAt
    refine ⟨(hx.sub_const _).congr_of_eventuallyEq he,?_⟩
    simp only [D,he.fderiv_eq,fderiv_sub_const]
    exact hsp
  · have he : p.δ ∘ r =ᶠ[𝓝 x] fun y => p.edge (i+1) - r y :=
      h.comp_tendsto hx.continuousAt
    refine ⟨(hx.const_sub _).congr_of_eventuallyEq he,?_⟩
    rw [← hsp]
    apply Finset.sum_congr rfl
    intro j _
    rw [D,he.fderiv_eq,fderiv_const_sub]
    exact neg_sq (D (e j) r x)

end Reciprocal
end FlatContainers.Sob
