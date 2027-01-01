import Gpt.FlatDomainRatio
import Gpt.FlatDomainSine
import Mathlib.Topology.MetricSpace.Bounded

/-!
The compact core consists of the admissible Rayleigh bounds obtained
from linear trial spaces supported on a compact subset of U. From the
core variational law we prove spectral convergence along the exhaustion
of an arbitrary finite-area open set by intersections with balls.
-/
noncomputable section
namespace FlatContainers.Plane.Spectrum
open Real MeasureTheory Set Variational Filter Topology
open scoped ENNReal Pointwise

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {U V : Region} {j : ℕ} {S : Spectrum}

def coreCosts (A : Region → Form H K) (U : Region) (j : ℕ) :=
  {b : ℝ | ∃ L : Region, IsCompact L ∧ L ⊆ U ∧ b ∈ (A L).admissible j}

structure Core (S : Spectrum) (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  A : Region → Form H K
  trial : ∀ {U j}, Body U → 1 ≤ j → (coreCosts A U j).Nonempty
  law : ∀ {U j}, Body U → 1 ≤ j → S.value U j = sInf (coreCosts A U j)
  coordinates : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (S.value U))

namespace Core
variable (d : S.Core H K)

lemma lower (U : Region) (j : ℕ) : BddBelow (coreCosts d.A U j) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,hc⟩
  exact hc.1

include d in
lemma mono (hu : Body U) (hv : Body V) (hs : V ⊆ U) (hj : 1 ≤ j) :
    S.value U j ≤ S.value V j := by
  rw [d.law hu hj,d.law hv hj]
  refine le_csInf (d.trial hv hj) ?_
  rintro b ⟨L,hl,hv',hb⟩
  exact csInf_le (d.lower U j) ⟨L,hl,hv'.trans hs,hb⟩

lemma approximate (hu : Body U) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ coreCosts d.A U j, b < S.value U j + ε := by
  by_contra! h
  have hh : S.value U j + ε ≤ sInf (coreCosts d.A U j) := le_csInf (d.trial hu hj) h
  rw [← d.law hu hj] at hh
  linarith only [hh,hε]

include d in
lemma exhaustion (hu : Body U) : Riesz.Exhaustion (S.value U) := by
  obtain ⟨c,hc⟩ := hu.inhabited
  let V (m : ℕ) := U ∩ Metric.ball c ((m:ℝ)+1)
  have hv (m : ℕ) : Body (V m) := by
    refine ⟨hu.toRegular.subset inter_subset_left (hu.opens.inter Metric.isOpen_ball),
      ⟨c,hc,Metric.mem_ball_self (by positivity)⟩⟩
  refine ⟨fun m => S.value (V m),
    fun m => d.coordinates (hv m) (Metric.isBounded_ball.subset inter_subset_right),
    fun m _ hi => S.positive (hv m) hi,fun m _ _ hi hij => S.mono (hv m) hi hij,?_⟩
  intro i hi
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b,⟨L,hl,hs,hb⟩,hε'⟩ := d.approximate hu hi hε
  obtain ⟨R,hR⟩ := hl.isBounded.subset_ball c
  obtain ⟨M,hM⟩ := exists_nat_gt R
  refine ⟨M,?_⟩
  intro m hm
  have hh : R ≤ (m:ℝ)+1 :=
    le_trans hM.le ((show (M:ℝ) ≤ m by exact_mod_cast hm).trans (by linarith))
  have hl' : L ⊆ V m := subset_inter hs (hR.trans (Metric.ball_subset_ball hh))
  have hupper : S.value (V m) i ≤ b := by
    rw [d.law (hv m) hi]
    exact csInf_le (d.lower _ _) ⟨L,hl,hl',hb⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (d.mono hu (hv m) inter_subset_left hi))]
  linarith only [hupper,hε']

end Core
end FlatContainers.Plane.Spectrum
