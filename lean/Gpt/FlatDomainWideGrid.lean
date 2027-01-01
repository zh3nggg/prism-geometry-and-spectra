import Gpt.FlatDomainWideAverage

/-!
Ordinary limit of the first means on opened covers. The error is
one-sided, uniform over the Fourier shift and explicit before taking
the limit. The envelope lower count requires no interchange of limits.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll Gauge
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {v E t s : ℝ} {a b : UnitPhase} {k n : ℕ}

open Cells

lemma grid_shift (c : Deck) {q : ℕ} (i : Fin q) :
    ∃ r : ℝ, ∀ t, Grid.phase (orbit c t) i = orbit c (r+t) := by
  obtain ⟨r,_,hr⟩ := onto c (Grid.phase one i)
  refine ⟨r,fun t => Subtype.ext ?_⟩
  have he := orbit_step c r (r+t)
  rw [add_sub_cancel_left,hr] at he
  change carrier t c.step * (1 * Grid.root q ^ i.val) = _ at he
  rw [one_mul] at he
  exact he

def means (ho : c.Opened U) (hv : 0 < v) (E : ℝ) (s : ℝ) :=
  (lane ho hv (orbit c s)).mean E

lemma continuous_means (ho : c.Opened U) (hv : 0 < v) (E : ℝ) :
    Continuous (means ho hv E) := by
  have he : means ho hv E = fun s => ∑ i ∈ Finset.range ((envelope ho hv).n E),
      max (E-levels ho hv i s) 0 :=
    funext fun s => (lane ho hv (orbit c s)).padded (count_lane ho hv _ _)
  rw [he]
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_const.sub (continuous_levels ho hv i)).max continuous_const)

lemma continuous_grid (ho : c.Opened U) (hv : 0 < v) (E : ℝ) (q : ℕ) :
    Continuous (fun t => phaseSum ho hv (orbit c t) q E) := by
  unfold phaseSum
  refine continuous_finsetSum _ (fun i _ => ?_)
  obtain ⟨r,hr⟩ := grid_shift c i
  simp_rw [hr]
  exact (continuous_means ho hv E).comp (continuous_const.add continuous_id)

lemma average_grid (ho : c.Opened U) (hv : 0 < v) (E : ℝ) (q : ℕ) :
    avg c.freq (fun t => phaseSum ho hv (orbit c t) q E) =
      q * avg c.freq (means ho hv E) := by
  choose r hr using fun i : Fin q => grid_shift c i
  have hp : Function.Periodic (means ho hv E) (2*c.freq) := by
    intro t
    unfold means
    rw [circular c t]
  have he (i : Fin q) :
      Continuous (fun t => means ho hv E (r i+t)) :=
    (continuous_means ho hv E).comp (continuous_const.add continuous_id)
  unfold phaseSum
  simp_rw [hr]
  change avg c.freq (fun t => ∑ i : Fin q, means ho hv E (r i+t)) = _
  rw [avg_sum _ _ _ he]
  simp_rw [avg_shift hp (continuous_means ho hv E)]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def deficit (ho : c.Opened U) (hv : 0 < v) (E : ℝ) :=
  E^2/8-avg c.freq (means ho hv E)

theorem credit (ho : c.Opened U) (hv : 0 < v) (he : 0 ≤ E) (n : ℕ) :
    deficit ho hv E ≤ debt (book ho hv n) (n+2) E ∧
    debt (book ho hv n) (n+2) E ≤ deficit ho hv E + allowance ho hv E/(n+2:ℕ) := by
  let q := n+2
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hl := avg_le c.pos_freq
    (continuous_const (y:=(book ho hv n).mean E)) (continuous_grid ho hv E q)
    (fun t => Cells.reverse ho hv (orbit c t) (Nat.succ_pos _) E)
  have hu := avg_le c.pos_freq (continuous_grid ho hv E q)
    (continuous_const (y:=(book ho hv n).mean E + allowance ho hv E))
    (fun t => sub_le_iff_le_add.mp (Cells.forward ho hv he (orbit c t) n))
  rw [avg_const c.pos_freq,average_grid] at hl hu
  unfold deficit debt
  refine ⟨sub_le_sub_left ((div_le_iff₀' hp).mpr hl) _,?_⟩
  have hi := (le_div_iff₀' hp).mpr hu
  rw [add_div] at hi
  unfold q at hi
  linarith only [hi]

lemma fade (x : ℝ) : Tendsto (fun n : ℕ => x/(n+2:ℕ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

theorem ordinary (ho : c.Opened U) (hv : 0 < v) (he : 0 ≤ E) :
    Tendsto (fun n => debt (book ho hv n) (n+2) E) atTop (𝓝 (deficit ho hv E)) := by
  have ht := (tendsto_const_nhds (x:=deficit ho hv E)).add (fade (allowance ho hv E))
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (credit ho hv he n).1) (fun n => (credit ho hv he n).2)

theorem forward (ho : c.Opened U) (hv : 0 < v) (E : ℝ) (k : ℕ) :
    deficit ho hv E ≤ E^2/8-k*E+(envelope ho hv).pre k +
      cost (envelope ho hv) (ratio c v) k := by
  have hc : Continuous (F ho hv k) := by
    change Continuous (fun t => ∑ i ∈ Finset.range k, levels ho hv i t)
    exact continuous_finsetSum _ (fun i _ => continuous_levels ho hv i)
  have hh := avg_le c.pos_freq
    (show Continuous (fun t => k*E-F ho hv k t) from continuous_const.sub hc)
    (continuous_means ho hv E) (fun t => (lane ho hv (orbit c t)).best E k)
  rw [avg_sub _ continuous_const hc,avg_const c.pos_freq] at hh
  unfold deficit
  linarith only [hh,integral_rate ho hv k]

end FlatContainers.Phase.Wide

