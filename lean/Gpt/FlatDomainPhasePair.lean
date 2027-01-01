import Gpt.FlatDomainPhaseTwist
import Gpt.FlatDomainPhaseWindow
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Order.IsLUB

/-!
Antipodal pairing, uniform divergence and the exact rankwise infimum.
Opposite target phases have total displacement exactly pi. Taking the
infimum before summing keeps the minimising phase free at each rank.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

def other (b : UnitPhase) : UnitPhase := ⟨-b.val,by rw [norm_neg,b.property]⟩
def one : UnitPhase := ⟨1,norm_one⟩

namespace Gauge

lemma lift_pair (a b : UnitPhase) :
    ∃ r s : ℝ, |r| + |s| = π ∧ Complex.exp (↑r*Complex.I)*a.val = b.val ∧
      Complex.exp (↑s*Complex.I)*a.val = -b.val := by
  let z := b.val/a.val
  let r := Complex.arg z
  have ha : a.val ≠ 0 := norm_ne_zero_iff.mp (by rw [a.property]; norm_num)
  have hz : ‖z‖ = 1 := by unfold z; rw [norm_div,a.property,b.property,div_one]
  have hr : Complex.exp (↑r*Complex.I) = z := by
    simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  have hb : z*a.val = b.val := div_mul_cancel₀ _ ha
  have hr' : Complex.exp (↑r*Complex.I)*a.val = b.val := by rw [hr,hb]
  rcases le_total r 0 with hl|hl
  · have hs : -π < r := Complex.neg_pi_lt_arg _
    refine ⟨r,r+π,?_,hr',?_⟩
    · rw [abs_of_nonpos hl,abs_of_nonneg (by linarith : 0 ≤ r+π)]; ring
    rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I,hr,mul_neg_one,
      neg_mul,hb]
  · have hs : r ≤ π := Complex.arg_le_pi _
    refine ⟨r,r-π,?_,hr',?_⟩
    · rw [abs_of_nonneg hl,abs_of_nonpos (by linarith : r-π ≤ 0)]; ring
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,Complex.exp_pi_mul_I,hr,div_neg,div_one,
      neg_mul,hb]

lemma opposed (c : Deck) (a b : UnitPhase) :
    ∃ r s : ℝ, |r| + |s| = c.freq ∧ carrier r c.step*a.val = b.val ∧
      carrier s c.step*a.val = (other b).val := by
  obtain ⟨r,s,hr,h₀,h₁⟩ := lift_pair a b
  have he (x : ℝ) : carrier (x/c.P) c.step = Complex.exp (↑x*Complex.I) := by
    rw [carrier_eq]
    change Complex.exp (↑(x/c.P*c.P)*Complex.I) = _
    rw [div_mul_cancel₀ _ c.pos.ne']
  refine ⟨r/c.P,s/c.P,?_,by rw [he,h₀],by rw [he,h₁]; rfl⟩
  rw [abs_div,abs_div,abs_of_pos c.pos,← add_div,hr]
  rfl

variable {U : Region} {v : ℝ} {c : Deck}

lemma reach (ho : c.Opened U) (hv : 0 < v) (a b : UnitPhase) (i : ℕ) :
    (lane ho hv b).z i ≤ up (ratio c v) ((lane ho hv a).z i) ∧
    (lane ho hv b).z i + (lane ho hv (other b)).z i ≤
      2*((lane ho hv a).z i + √(ratio c v * (lane ho hv a).z i) + ratio c v) := by
  obtain ⟨r,s,hr,h₀,h₁⟩ := opposed c a b
  let X := (lane ho hv a).z i
  let Y := (lane ho hv b).z i
  let Z := (lane ho hv (other b)).z i
  let R := √v* |r|
  let S := √v* |s|
  have hx : 0 ≤ X := (lane ho hv a).pos i
  have hy : 0 ≤ Y := (lane ho hv b).pos i
  have hz : 0 ≤ Z := (lane ho hv (other b)).pos i
  have hR : 0 ≤ R := by unfold R; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have he : √(ratio c v) = R+S := by
    unfold ratio R S
    rw [Real.sqrt_mul hv.le,Real.sqrt_sq c.pos_freq.le,← mul_add,hr]
  have hy' : Y ≤ (√X+R)^2 := (Real.sqrt_le_iff.mp (scaled ho hv h₀ i)).2
  have hz' : Z ≤ (√X+S)^2 := (Real.sqrt_le_iff.mp (scaled ho hv h₁ i)).2
  change Y ≤ (√X+√(ratio c v))^2 ∧ Y+Z ≤ 2*(X+√(ratio c v*X)+ratio c v)
  have hh : (R+S)^2 = ratio c v := by rw [← he,Real.sq_sqrt (ratio_pos c hv).le]
  rw [Real.sqrt_mul (ratio_pos c hv).le,he]
  refine ⟨hy'.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2),?_⟩
  linarith only [hy',hz',hh,Real.sq_sqrt hx,mul_nonneg hR hS,sq_nonneg R,sq_nonneg S]

end Gauge

def bottom (A : UnitPhase → Ladder) (i : ℕ) := sInf (Set.range fun a => (A a).z i)

lemma bottom_glb (A : UnitPhase → Ladder) (i : ℕ) :
    IsGLB (Set.range (fun a => (A a).z i)) (bottom A i) := by
  refine isGLB_csInf ?_ ?_
  · exact ⟨_,⟨one,rfl⟩⟩
  exact ⟨0,by rintro _ ⟨a,rfl⟩; exact (A a).pos i⟩

lemma bottom_pos (A : UnitPhase → Ladder) (i : ℕ) : 0 ≤ bottom A i :=
  (bottom_glb A i).2 (by rintro _ ⟨a,rfl⟩; exact (A a).pos i)

lemma bottom_lim (A : UnitPhase → Ladder) (i : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hf : Continuous f) (h : ∀ a, x ≤ f ((A a).z i)) : x ≤ f (bottom A i) := by
  have hh := (bottom_glb A i).mem_closure ⟨_,⟨one,rfl⟩⟩
  exact closure_minimal (s := Set.range fun a => (A a).z i) (t := {y | x ≤ f y})
    (by rintro _ ⟨a,rfl⟩; exact h a) (isClosed_le continuous_const hf) hh

lemma up_mono (ρ : ℝ) : Monotone (up ρ) := by
  intro x y h
  unfold up
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt h) _) 2

variable {U : Region} {v : ℝ} {c : Deck}

lemma reach_bottom (ho : c.Opened U) (hv : 0 < v) (b : UnitPhase) (i : ℕ) :
    (lane ho hv b).z i ≤ up (ratio c v) (bottom (lane ho hv) i) :=
  bottom_lim _ _ (by unfold up; fun_prop) (fun a => (Gauge.reach ho hv a b i).1)

def envelope (ho : c.Opened U) (hv : 0 < v) : Ladder where
  z := bottom (lane ho hv)
  pos := bottom_pos _
  ordered i j hij := (bottom_glb _ j).2 (by
    rintro _ ⟨a,rfl⟩
    exact ((bottom_glb _ i).1 ⟨a,rfl⟩).trans ((lane ho hv a).ordered hij))
  escapes E := by
    obtain ⟨i,hi⟩ := (lane ho hv one).escapes (up (ratio c v) E)
    exact ⟨i,lt_of_not_ge (fun h => hi.not_ge ((reach_bottom ho hv one i).trans (up_mono _ h)))⟩

lemma lower_envelope (ho : c.Opened U) (hv : 0 < v) :
    Envelope (lane ho hv) (envelope ho hv) := bottom_glb _

lemma pair_cell (ho : c.Opened U) (hv : 0 < v) (b : UnitPhase) (i : ℕ) :
    (lane ho hv b).z i+(lane ho hv (other b)).z i ≤
      2*((envelope ho hv).z i+√(ratio c v*(envelope ho hv).z i)+ratio c v) :=
  bottom_lim (lane ho hv) i (f:=fun x => 2*(x+√(ratio c v*x)+ratio c v))
    (by fun_prop) (fun a => (Gauge.reach ho hv a b i).2)

lemma root_sum (L : Ladder) (k : ℕ) {ρ : ℝ} (hr : 0 ≤ ρ) :
    (∑ i ∈ Finset.range k, √(ρ*L.z i)) ≤ √(ρ*k*L.pre k) := by
  have hh := sq_sum_le_card_mul_sum_sq (s:=Finset.range k) (f:=fun i => √(ρ*L.z i))
  have he (i : ℕ) : √(ρ*L.z i)^2 = ρ*L.z i := Real.sq_sqrt (mul_nonneg hr (L.pos _))
  simp only [Finset.card_range,he,← Finset.mul_sum] at hh
  apply Real.le_sqrt_of_sq_le
  unfold Ladder.pre
  linarith only [hh]

theorem pair_prefix (ho : c.Opened U) (hv : 0 < v) (b : UnitPhase) (k : ℕ) :
    (lane ho hv b).pre k+(lane ho hv (other b)).pre k ≤
      2*((envelope ho hv).pre k+√(ratio c v*k*(envelope ho hv).pre k)+ratio c v*k) := by
  have hh := Finset.sum_le_sum (s:=Finset.range k) (fun i _ => pair_cell ho hv b i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  have ht := root_sum (envelope ho hv) k (ratio_pos c hv).le
  unfold Ladder.pre at ht ⊢
  linarith only [hh,ht]

end FlatContainers.Phase

