import Gpt.FlatDomainFibers
import Gpt.FlatDomainMoments

/-!
The two measures in the cutoff calculation are determined by the same
mass density and the same function η² of the partition distance.
-/
noncomputable section
namespace FlatContainers.Sections.Family
open Real Set MeasureTheory Filter Variational
open scoped ENNReal NNReal

variable {f : Family} {n q : ℝ → ℝ} {N : ℕ}

def axis {B : ℝ} (p : Partition B N) (s : ℝ) : ℝ≥0 :=
  ⟨Real.sinh (3*p.δ s/2)^2, sq_nonneg _⟩

lemma axis_meas {B : ℝ} (p : Partition B N) : Measurable (axis p) := by
  have hh := p.continuous
  unfold axis
  fun_prop

def damp {B : ℝ} (p : Partition B N) (n : ℝ → ℝ) (s : ℝ) := n s * (axis p s:ℝ)

def push (f : Family) (p : Partition f.B N) (n : ℝ → ℝ) :=
  (f.base.withDensity fun s => ENNReal.ofReal (n s)).map (axis p)

lemma push_finite (p : Partition f.B N) (hi : Integrable n f.base) :
    IsFiniteMeasure (f.push p n) := by
  let : IsFiniteMeasure (f.base.withDensity (fun s => ENNReal.ofReal (n s))) :=
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  exact Measure.isFiniteMeasure_map _ _

lemma push_eval (p : Partition f.B N) (hm : Measurable n) (hp : ∀ s, 0 ≤ n s)
    {v : ℝ≥0 → ℝ} (hv : Measurable v) :
    (∫ y, v y ∂f.push p n) = ∫ s, n s * v (axis p s) ∂f.base := by
  rw [push,integral_map (axis_meas p).aemeasurable hv.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

lemma push_total (p : Partition f.B N) (hm : Measurable n) (hp : ∀ s, 0 ≤ n s) :
    (f.push p n).real univ = ∫ s, n s ∂f.base := by
  have he := push_eval (f := f) p hm hp (measurable_const (a := (1:ℝ)))
  simpa only [integral_const,smul_eq_mul,mul_one] using he

lemma push_first (p : Partition f.B N) (hm : Measurable n) (hp : ∀ s, 0 ≤ n s) :
    first (f.push p n) = ∫ s, damp p n s ∂f.base :=
  push_eval p hm hp (v := fun y => (y:ℝ)) (by fun_prop)

lemma push_integrable (p : Partition f.B N) (hm : Measurable n) (hp : ∀ s, 0 ≤ n s)
    (hi : Integrable (damp p n) f.base) :
    Integrable (fun y : ℝ≥0 => (y:ℝ)) (f.push p n) := by
  have hv : Measurable (fun y : ℝ≥0 => (y:ℝ)) := by fun_prop
  rw [push,integrable_map_measure hv.aestronglyMeasurable (axis_meas p).aemeasurable,
    integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,Function.comp_apply]
  exact hi

lemma cost_damp (p : Partition f.B N) (n : ℝ → ℝ) :
    damp p (f.cost n) = f.cost (damp p n) := by
  ext s
  unfold damp cost
  ring

lemma push_cost_first (p : Partition f.B N) (h : f.Test n q) :
    first (f.push p (f.cost n)) = ∫ s, f.cost (damp p n) s ∂f.base := by
  rw [push_first p h.measurable_cost h.cost_pos,cost_damp]

lemma push_cost_integrable (p : Partition f.B N) (h : f.Test n q)
    {q' : ℝ → ℝ} (h' : f.Test (damp p n) q') :
    Integrable (fun y : ℝ≥0 => (y:ℝ)) (f.push p (f.cost n)) := by
  apply push_integrable p h.measurable_cost h.cost_pos
  rw [cost_damp]
  exact h'.integrable_cost

end FlatContainers.Sections.Family
