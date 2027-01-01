import Gpt.FlatDomainSobCircle
import Gpt.FlatDomainVector

/-!
The actual nonnegative scalar multipliers and all single-piece
restrictions are bounded and Lipschitz for a circular chart.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter Sections Sections.Family Variational Real
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [PseudoMetricSpace E] {N : ℕ} {B z t : ℝ} {r : E → ℝ}
    {p : Partition B N} {i : ℕ}

def PositiveLip (φ : E → ℝ) :=
  (∃ L, LipschitzWith L φ) ∧ (∀ x, 0 ≤ φ x) ∧ ∃ C, ∀ x, |φ x| ≤ C

lemma compose_lip {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hb : ∀ x, f x ∈ Icc 0 B) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ K, LipschitzWith K (g ∘ f) := by
  obtain ⟨K,hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 B)
    isCompact_Icc
  refine ⟨K*L,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  exact (hK.dist_le_mul _ (hb x) _ (hb y)).trans ((mul_le_mul_of_nonneg_left
    (hf.dist_le_mul x y) K.coe_nonneg).trans_eq (by rw [NNReal.coe_mul,mul_assoc]))

lemma hyperbolic {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hb : ∀ x, f x ∈ Icc 0 B) :
    PositiveLip (fun x => Real.sinh (3*f x/2)) := by
  have hh (x : E) : 0 ≤ Real.sinh (3*f x/2) := Real.sinh_nonneg_iff.mpr (by
    linarith only [(hb x).1])
  refine ⟨compose_lip hf hb (g := fun z => Real.sinh (3*z/2)) (by fun_prop),hh,
    Real.sinh (3*B/2),?_⟩
  intro x
  rw [abs_of_nonneg (hh x),Real.sinh_le_sinh]
  linarith only [(hb x).2]

namespace Circle
variable (c : Circle B r)
include c

lemma weight (p : Partition B N) : PositiveLip (eta p ∘ r) :=
  hyperbolic (c.delta p) (c.delta_range p)

lemma piece (p : Partition B N) (hi : i < N) :
    PositiveLip ((r ⁻¹' p.arc i).indicator (eta p ∘ r)) := by
  have he : (r ⁻¹' p.arc i).indicator (eta p ∘ r) =
      fun x => Real.sinh (3*p.cone i (r x)/2) := by
    funext x
    by_cases h : r x ∈ p.arc i
    · rw [indicator_of_mem (show x ∈ r ⁻¹' p.arc i from h),cone_eq p hi h]
      rfl
    · rw [indicator_of_notMem (show x ∉ r ⁻¹' p.arc i from h),cone_off p h]
      simp
  rw [he]
  exact hyperbolic (c.tent p hi) (B := B) (fun x =>
    ⟨cone_nonneg _ _ _,(cone_bound p hi (c.range x)).1.trans (c.range x).2⟩)

lemma truncation (p : Partition B N) (hz : 0 < z) :
    PositiveLip ((χ z ∘ axis p) ∘ r) := by
  obtain ⟨⟨L,hl⟩,hp,M,hm⟩ := c.weight p
  have hb (x : E) : (eta p ∘ r) x ∈ Icc 0 M :=
    ⟨hp x,(le_abs_self _).trans (hm x)⟩
  obtain ⟨K,hK⟩ := compose_lip hl hb (g := fun y => 1-y^2/z) (by fun_prop)
  refine ⟨⟨K,hK.max_const 0⟩,fun _ => le_max_right _ _,1,?_⟩
  intro x
  change |χ z (axis p (r x))| ≤ 1
  unfold χ
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (div_nonneg (NNReal.coe_nonneg _) hz.le)) zero_le_one

end Circle

lemma surviving (p : Partition B N) (ht : 0 < t) (s : ℝ)
    (h : 0 < χ (levelZ t) (axis p s)) : p.δ s < t := by
  have hz := levelZ_pos ht
  have hh : (axis p s:ℝ) < levelZ t := by
    have hu : 0 < 1 - (axis p s:ℝ)/levelZ t := by
      rcases lt_max_iff.mp h with hh|hh
      · exact hh
      · exact False.elim (lt_irrefl _ hh)
    exact (div_lt_one hz).mp (sub_pos.mp hu)
  by_contra! hle
  have hh' : Real.sinh (3*t/2) ≤ Real.sinh (3*p.δ s/2) :=
    Real.sinh_le_sinh.mpr (by linarith)
  exact hh.not_ge (pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hh' 2)

end FlatContainers.Sob
