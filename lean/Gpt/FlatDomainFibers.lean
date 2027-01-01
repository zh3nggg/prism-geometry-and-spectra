import Gpt.FlatDomainEqualMass

/-!
For each vector use its mass and energy densities on the reciprocal
coordinate. A proper section is governed by the interval inequality.
A section with a complete circle is allowed whenever L² ≥ 63/8.
-/
noncomputable section
namespace FlatContainers.Sections.Family
open Real Set MeasureTheory Filter
open scoped ENNReal

variable {f : Family} {n q : ℝ → ℝ} {μ E : ℝ} {N : ℕ}

structure Test (f : Family) (n q : ℝ → ℝ) : Prop where
  measurable : Measurable n
  positive : ∀ s, 0 ≤ n s
  integrable : Integrable n f.base
  energy : Integrable q f.base
  nonnegative : ∀ᵐ s ∂f.base, 0 ≤ q s
  vertical : ∀ᵐ s ∂f.base, π^2*n s ≤ (f.u s)^2*q s ∨ 63/8 ≤ (f.u s)^2

def cost (f : Family) (n : ℝ → ℝ) (s : ℝ) := 9/4*n s/f.u s^2

namespace Test
variable (h : f.Test n q)
include h

lemma measurable_cost : Measurable (f.cost n) :=
  (measurable_const.mul h.measurable).div (f.measurable.pow_const 2)

lemma cost_pos (s : ℝ) : 0 ≤ f.cost n s :=
  div_nonneg (mul_nonneg (by norm_num) (h.positive _)) (sq_nonneg _)

lemma local_estimate (hμ : 18 ≤ μ) :
    ∀ᵐ s ∂f.base, f.cost n s ≤ 0.228*q s + 0.016*μ*n s := by
  have he : ∀ᵐ s ∂f.base, s ∈ Ioc 0 f.B := ae_restrict_mem measurableSet_Ioc
  filter_upwards [h.vertical,h.nonnegative,he] with s hsec hq hs
  have hn := h.positive s
  have hp := sq_pos_of_pos (f.positive s hs)
  have hμ' : 0 ≤ μ := by linarith only [hμ]
  unfold cost
  rcases hsec with hproper | hwhole
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hg := mul_le_mul_of_nonneg_right Flat.fk.2.2.le hq
    refine le_trans ?_ hg
    apply (div_le_iff₀ hp).mpr
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 4*π^2)).mpr
    linarith only [hproper]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    apply (div_le_iff₀ hp).mpr
    have hu : 18*(63/8) ≤ μ*f.u s^2 :=
      mul_le_mul hμ hwhole (by norm_num) hμ'
    linarith only [mul_le_mul_of_nonneg_right hu hn,hn]

lemma integrable_cost : Integrable (f.cost n) f.base := by
  apply ((h.energy.const_mul 0.228).add
    (h.integrable.const_mul (0.016*18))).mono' h.measurable_cost.aestronglyMeasurable
  filter_upwards [h.local_estimate (μ := 18) le_rfl] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (h.cost_pos s)]
  exact hs

theorem transverse (hμ : 18 ≤ μ) :
    (∫ s, f.cost n s ∂f.base) ≤
      0.228*(∫ s, q s ∂f.base) + 0.016*μ*(∫ s, n s ∂f.base) := by
  have hh := integral_mono_ae h.integrable_cost
    ((h.energy.const_mul 0.228).add (h.integrable.const_mul (0.016*μ))) (h.local_estimate hμ)
  simp only [Pi.add_apply] at hh
  rwa [integral_add (h.energy.const_mul 0.228) (h.integrable.const_mul (0.016*μ)),
    integral_const_mul,integral_const_mul] at hh
end Test

lemma arc_sum (p : Partition f.B N) (hn : Integrable n f.base) :
    (∑ i ∈ Finset.range N, ∫ s in p.arc i, n s ∂f.base) = ∫ s, n s ∂f.base := by
  have hu : (⋃ i ∈ Finset.range N, p.arc i) = Ioc 0 f.B := by
    ext s
    rw [mem_iUnion₂]
    simp only [Finset.mem_range]
    exact ⟨fun ⟨i,hi,his⟩ =>
      Ioc_subset_Ioc (p.bounds hi.le).1 (p.bounds hi).2 his,fun h => by
        obtain ⟨i,hi,his⟩ := p.cover h
        exact ⟨i,hi,his⟩⟩
  rw [← integral_biUnion_finset (s := p.arc) _ (fun _ _ => measurableSet_Ioc) _
    (fun _ _ => hn.integrableOn),hu,base,Measure.restrict_restrict measurableSet_Ioc,inter_self]
  intro i hi j hj hne
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hne with h|h
  · exact Ioc_disjoint_Ioc_of_le (p.mono (show i+1 ≤ j by omega) hj'.le)
  · exact (Ioc_disjoint_Ioc_of_le (p.mono (show j+1 ≤ i by omega) hi'.le)).symm

/-- Faber–Krahn is an input on each of the small individual pieces.
There is no first-eigenvalue hypothesis for their union. -/
def Pieces (f : Family) (p : Partition f.B N) (n q : ℝ → ℝ) : Prop :=
  ∀ i < N, 18.15*(∫ s in p.arc i, n s ∂f.base) ≤
    f.occupied.real (p.arc i)*(∫ s in p.arc i, q s ∂f.base)

theorem pieces_estimate (hE : 18 ≤ E) {p : Partition f.B (Slices.arcs E)}
    (hp : f.EqualMass p) (h : f.Test n q) (hk : f.Pieces p n q) :
    E*(∫ s, n s ∂f.base) ≤ 0.662*(∫ s, q s ∂f.base) := by
  obtain ⟨hN,hB,_⟩ := Slices.arc_bounds hE
  have hN' : (0:ℝ) < Slices.arcs E := by exact_mod_cast hN
  have hl (i : ℕ) (hi : i ∈ Finset.range (Slices.arcs E)) :
      18.15*(∫ s in p.arc i, n s ∂f.base) ≤
        (1/(Slices.arcs E:ℝ))*(∫ s in p.arc i, q s ∂f.base) := by
    have hi' := Finset.mem_range.mp hi
    rw [← hp i hi']
    exact hk i hi'
  have hh := Finset.sum_le_sum hl
  rw [← Finset.mul_sum,← Finset.mul_sum,arc_sum p h.integrable,arc_sum p h.energy] at hh
  have hn := integral_nonneg (μ := f.base) h.positive
  have hq := integral_nonneg_of_ae h.nonnegative
  rw [div_mul_eq_mul_div,one_mul] at hh
  have hs := (le_div_iff₀ hN').mp hh
  linarith only [mul_le_mul_of_nonneg_right hB hn,hs,hq]

end FlatContainers.Sections.Family
