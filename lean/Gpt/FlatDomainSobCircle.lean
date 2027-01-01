import Gpt.FlatDomainSobMoments
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
A single circular Lipschitz bound controls the distance to the knots
of every partition and each individual tent. The representative may
jump between 0 and B. No Lipschitz continuity of that representative
as a real function is required.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter Sections Sections.Family Variational Real
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [PseudoMetricSpace E] {N : ℕ} {B : ℝ} {r : E → ℝ}
    {p : Partition B N} {i : ℕ}

structure Circle (B : ℝ) (r : E → ℝ) where
  K : ℝ≥0
  range : ∀ x, r x ∈ Icc 0 B
  close : ∀ x y, |r x - r y| ≤ (K:ℝ)*dist x y ∨
    r x + (B-r y) ≤ (K:ℝ)*dist x y ∨ r y + (B-r x) ≤ (K:ℝ)*dist x y

lemma cone_nonneg (p : Partition B N) (i : ℕ) (s : ℝ) : 0 ≤ p.cone i s := le_max_right _ _

lemma delta_nonneg (p : Partition B N) (s : ℝ) : 0 ≤ p.δ s :=
  Finset.sum_nonneg fun i _ => cone_nonneg _ i _

lemma cone_bound (p : Partition B N) (hi : i < N) {s : ℝ} (hs : s ∈ Icc 0 B) :
    p.cone i s ≤ s ∧ p.cone i s ≤ B-s := by
  constructor
  · exact max_le ((min_le_left _ _).trans (sub_le_self _ (p.bounds hi.le).1)) hs.1
  · exact max_le ((min_le_right _ _).trans (by linarith only [(p.bounds hi).2]))
      (sub_nonneg.mpr hs.2)

lemma cone_le (p : Partition B N) (hi : i < N) (s : ℝ) : p.cone i s ≤ p.δ s :=
  Finset.single_le_sum (f := fun i => p.cone i s)
    (fun i _ => cone_nonneg p i s) (Finset.mem_range.mpr hi)

lemma cone_eq (p : Partition B N) (hi : i < N) {s : ℝ} (hs : s ∈ p.arc i) :
    p.cone i s = p.δ s := by
  rw [p.delta_on hi hs]
  exact max_eq_left (le_min (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2))

lemma cone_off (p : Partition B N) {s : ℝ} (hs : s ∉ p.arc i) : p.cone i s = 0 := by
  apply max_eq_right
  by_cases h : p.edge i < s
  · exact (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_ge (fun hh => hs ⟨h,hh⟩)))
  · exact (min_le_left _ _).trans (sub_nonpos.mpr (le_of_not_gt h))

lemma cone_diff (p : Partition B N) (i : ℕ) (s t : ℝ) :
    |p.cone i s - p.cone i t| ≤ |s-t| := by
  unfold Partition.cone
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [show (s-p.edge i)-(t-p.edge i) = s-t by ring,
      show (p.edge (i+1)-s)-(p.edge (i+1)-t) = t-s by ring,abs_sub_comm t s]
  exact max_le le_rfl le_rfl

namespace Circle
variable (c : Circle B r)

lemma tent (p : Partition B N) (hi : i < N) :
    LipschitzWith c.K (p.cone i ∘ r) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,Function.comp_apply,Function.comp_apply]
  have no (x : E) := cone_nonneg p i (r x)
  obtain ⟨hx,hx'⟩ := cone_bound p hi (c.range x)
  obtain ⟨hy,hy'⟩ := cone_bound p hi (c.range y)
  rcases c.close x y with h|h|h
  · exact (cone_diff p i _ _).trans h
  · rw [abs_le]
    constructor <;> linarith only [no x,no y,hx,hy',h]
  · rw [abs_le]
    constructor <;> linarith only [no x,no y,hx',hy,h]

lemma delta_diff (p : Partition B N) (x y : E) :
    p.δ (r x) - p.δ (r y) ≤ (c.K:ℝ)*dist x y := by
  rcases (c.range x).1.eq_or_lt with h|h
  · rw [← h,p.zero]
    exact (sub_nonpos.mpr (delta_nonneg _ _)).trans (by positivity)
  obtain ⟨i,hi,hs⟩ := p.cover ⟨h,(c.range x).2⟩
  have hh := (c.tent p hi).dist_le_mul x y
  rw [Real.dist_eq,Function.comp_apply,Function.comp_apply,cone_eq p hi hs] at hh
  exact by linarith only [cone_le p hi (r y),(abs_le.mp hh).2]

lemma delta (p : Partition B N) : LipschitzWith c.K (p.δ ∘ r) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,Function.comp_apply,Function.comp_apply,abs_sub_le_iff]
  exact ⟨c.delta_diff p x y,by rw [dist_comm]; exact c.delta_diff p y x⟩

include c in
lemma delta_range (p : Partition B N) (x : E) : p.δ (r x) ∈ Icc 0 B := by
  refine ⟨delta_nonneg _ _,?_⟩
  rcases (c.range x).1.eq_or_lt with h|h
  · rw [← h,p.zero]; exact (c.range x).1.trans (c.range x).2
  obtain ⟨i,hi,hs⟩ := p.cover ⟨h,(c.range x).2⟩
  rw [← cone_eq p hi hs]
  exact (cone_bound _ hi (c.range x)).1.trans (c.range x).2

end Circle
end FlatContainers.Sob
