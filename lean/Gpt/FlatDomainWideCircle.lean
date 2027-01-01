import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Circle averaging over the two semicircles about an arbitrary centre.
A quadratic upper estimate on paired values yields an exact integral
bound. No smoothness of the functions being averaged is required.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real MeasureTheory Set intervalIntegral

variable {f g : ℝ → ℝ} {r : ℝ}

def avg (r : ℝ) (f : ℝ → ℝ) := (∫ x in (0:ℝ)..2*r, f x)/(2*r)

lemma avg_const (hr : 0 < r) (z : ℝ) : avg r (fun _ => z) = z := by
  rw [avg,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp

lemma avg_le (hr : 0 < r) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f t ≤ g t) : avg r f ≤ avg r g :=
  div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on (by positivity)
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun x _ => h x)) (by positivity)

lemma avg_sum {ι : Type*} (r : ℝ) (s : Finset ι) (F : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (F i)) : avg r (fun x => ∑ i ∈ s, F i x) =
    ∑ i ∈ s, avg r (F i) := by
  simp only [avg]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable _ _),
    Finset.sum_div]

lemma avg_sub (r : ℝ) (hf : Continuous f) (hg : Continuous g) :
    avg r (fun x => f x - g x) = avg r f - avg r g := by
  simp only [avg]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    sub_div]

lemma through (hp : Function.Periodic f (2*r)) (hf : Continuous f) (s : ℝ) :
    (∫ x in s..s+2*r, f x) = ∫ x in (0:ℝ)..2*r, f x := by
  have hh := intervalIntegral.integral_interval_sub_interval_comm
    (hf.intervalIntegrable s (s+2*r) (μ:=volume)) (hf.intervalIntegrable 0 (2*r))
    (hf.intervalIntegrable s 0)
  have he : (∫ x in s+2*r..2*r, f x) = ∫ x in s..0, f x := by
    have eq := intervalIntegral.integral_comp_add_right (a:=s) (b:=0) (f:=f) (2*r)
    rw [zero_add] at eq
    rw [← eq]
    simp only [show ∀ x, f (x+2*r) = f x from hp]
  rw [he,sub_self] at hh
  exact sub_eq_zero.mp hh

lemma avg_shift (hp : Function.Periodic f (2*r)) (hf : Continuous f) (s : ℝ) :
    avg r (fun x => f (s+x)) = avg r f := by
  rw [avg,avg,intervalIntegral.integral_comp_add_left,add_zero,through hp hf]

lemma pair_integral (hp : Function.Periodic f (2*r)) (hf : Continuous f) (s : ℝ) :
    (∫ x in (0:ℝ)..r, f (s+x)+f (s-x)) = ∫ x in (0:ℝ)..2*r, f x := by
  have h₀ : Continuous (fun x => f (s+x)) := by fun_prop
  have h₁ : Continuous (fun x => f (s-x)) := by fun_prop
  rw [intervalIntegral.integral_add (h₀.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
    sub_zero,add_zero,add_comm,intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    show s+r=s-r+2*r by ring,through hp hf]

lemma quadratic (a b d r : ℝ) :
    (∫ x in (0:ℝ)..r, 2*(a+b*x+d*x^2)) = (a+b*r/2+d*r^2/3)*(2*r) := by
  have h₀ : Continuous (fun x : ℝ => b*x) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => a+b*x) := by fun_prop
  have h₃ : Continuous (fun x : ℝ => d*x^2) := by fun_prop
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h₂.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const (h₀.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_id]
  norm_num
  ring

lemma avg_pair (hr : 0 < r) (hp : Function.Periodic f (2*r)) (hf : Continuous f)
    (s : ℝ) {a b d : ℝ}
    (h : ∀ x ∈ Icc 0 r, f (s+x)+f (s-x) ≤ 2*(a+b*x+d*x^2)) :
    avg r f ≤ a+b*r/2+d*r^2/3 := by
  have h₀ : Continuous (fun x => f (s+x)+f (s-x)) := by fun_prop
  have h₁ : Continuous (fun x : ℝ => 2*(a+b*x+d*x^2)) := by fun_prop
  apply (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
  rw [← pair_integral hp hf s,← quadratic]
  exact intervalIntegral.integral_mono_on hr.le (h₀.intervalIntegrable _ _)
    (h₁.intervalIntegrable _ _) h

end FlatContainers.Phase.Wide

