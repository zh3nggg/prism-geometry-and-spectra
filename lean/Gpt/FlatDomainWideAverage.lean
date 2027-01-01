import Gpt.FlatDomainWideDifference
import Gpt.FlatDomainWideCircle

/-!
Each level may choose its own centre of integration. Periodicity puts
the separate estimates back on a single common interval.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll Gauge
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {v E t s : ℝ} {a b : UnitPhase} {k n : ℕ}

lemma periodic_levels (ho : c.Opened U) (hv : 0 < v) (i : ℕ) :
    Function.Periodic (levels ho hv i) (2*c.freq) := by
  intro t
  unfold levels
  rw [circular c t]

def cost (L : Ladder) (ρ : ℝ) (k : ℕ) :=
  min (ρ*k*(3*k-1)/6) (√(ρ*k*L.pre k)+ρ*k/3)

lemma individual (ho : c.Opened U) (hv : 0 < v) (i : ℕ) :
    let z := (envelope ho hv).z i
    avg c.freq (levels ho hv i) ≤ z+ratio c v*(i+1/3:ℝ) ∧
    avg c.freq (levels ho hv i) ≤ z+√(ratio c v*z)+ratio c v/3 := by
  obtain ⟨a,ha⟩ := realized ho hv i
  obtain ⟨s,_,rfl⟩ := onto c a
  change levels ho hv i s = _ at ha
  dsimp only
  rw [← ha]
  constructor
  · refine (avg_pair c.pos_freq (periodic_levels ho hv i) (continuous_levels ho hv i) s
      (a:=levels ho hv i s) (b:=2*i*v*c.freq) (d:=v)
      (fun x hx => separate ho hv i s x hx.1 hx.2)).trans_eq ?_
    unfold ratio
    ring
  · refine (avg_pair c.pos_freq (periodic_levels ho hv i) (continuous_levels ho hv i) s
      (a:=levels ho hv i s) (b:=2*√v*√(levels ho hv i s)) (d:=v)
      (fun x hx => pair_modulus ho hv i s x hx.1)).trans_eq ?_
    rw [Real.sqrt_mul (ratio_pos c hv).le,ratio,Real.sqrt_mul hv.le,
      Real.sqrt_sq c.pos_freq.le]
    ring

lemma integral_rate (ho : c.Opened U) (hv : 0 < v) (k : ℕ) :
    avg c.freq (F ho hv k) ≤ (envelope ho hv).pre k +
      cost (envelope ho hv) (ratio c v) k := by
  have he : avg c.freq (F ho hv k) =
      ∑ i ∈ Finset.range k, avg c.freq (levels ho hv i) :=
    avg_sum c.freq (Finset.range k) (levels ho hv) (continuous_levels ho hv)
  rw [he,cost,add_min]
  apply le_min
  · refine (Finset.sum_le_sum (s:=Finset.range k) (fun i _ =>
      (individual ho hv i).1)).trans_eq ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    unfold Ladder.pre
    apply congrArg ((∑ i ∈ Finset.range k, (envelope ho hv).z i) + ·)
    have hh : ∑ i ∈ Finset.range k, ((i:ℝ)+1/3) = (k:ℝ)*(3*k-1)/6 := by
      clear he
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ,ih,Nat.cast_succ]
        ring
    rw [hh]
    ring
  · refine (Finset.sum_le_sum (s:=Finset.range k) (fun i _ =>
      (individual ho hv i).2)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,← add_assoc]
    refine add_le_add (add_le_add le_rfl (root_sum (envelope ho hv) k (ratio_pos c hv).le)) ?_
    exact le_of_eq (by ring)

end FlatContainers.Phase.Wide

