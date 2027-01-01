import Gpt.YangDimensionWeyl
import Gpt.YangDimensionStorage

/-!
Sharp comparison within the all-equality class, allowing repetitions.
A single cumulative residual certificate works in every dimension.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

open Fold Energy

namespace Weight

variable (w : Weight c)

lemma p_falls (hn : 0 < n) : w.p (n+1) < w.p n := by
  apply lt_of_lt_of_le (b := w.q n / ((n+1:ℕ):ℝ))
  · exact div_lt_div_of_pos_right (w.drop n) (by positivity)
  exact div_le_div_of_nonneg_left (w.pos n).le (by positivity)
    (Nat.cast_le.mpr (Nat.le_succ n))

def level (a : ℕ → ℝ) (n : ℕ) := w.probe a n + w.p (n+1)*mass c a n

lemma level_drop (a : ℕ → ℝ) (n : ℕ) :
    w.level a n - w.level a (n+1) =
      (w.p (n+1) - w.p (n+2))*mass c a (n+1) := by
  unfold level
  rw [w.probe_step,mass_step]
  ring

lemma level_zero (ha : Admissible c a) : w.level a 0 = 1 := by
  simp [level,ha.start,mass]

lemma lower (hc : 0 < c) (ha : Admissible c a) (hm : ∀ i, 0 ≤ mass c a i)
    {K : ℝ} (ht : Tendsto (fun n => a n / ladder c n) atTop (𝓝 K)) :
    ∀ n : ℕ, K ≤ w.level a n ∧ w.level a n ≤ 1 := by
  have he : Antitone (w.level a) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [← sub_nonneg,w.level_drop]
    exact mul_nonneg (sub_pos.mpr (w.p_falls (Nat.succ_pos i))).le (hm _)
  intro n
  refine ⟨le_of_tendsto (w.probe_tendsto hc ht) ?_,
    (he (Nat.zero_le n)).trans_eq (w.level_zero ha)⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  refine le_trans ?_ (he hi)
  exact le_add_of_nonneg_right (mul_nonneg (w.p_pos (Nat.succ_pos _)).le (hm _))

include w in
lemma zero_mass (ha : Admissible c a) (hm : ∀ i, 0 ≤ mass c a i)
    (hc : 0 < c) (ht : Tendsto (fun n => a n / ladder c n) atTop (𝓝 1)) :
    ∀ n, mass c a n = 0 := by
  have hu (n : ℕ) := le_antisymm (w.lower hc ha hm ht n).2 (w.lower hc ha hm ht n).1
  intro n
  cases n with
  | zero => simp [mass]
  | succ n =>
    have hh := w.level_drop a n
    rw [hu,hu,sub_self] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (sub_pos.mpr (w.p_falls (Nat.succ_pos n))).ne'

end Weight

theorem when_mass_nonneg (hc : 0 < c) (ha : Admissible c a) (hm : ∀ i, 0 ≤ mass c a i)
    {K : ℝ} (ht : Tendsto (fun n => a n / ladder c n) atTop (𝓝 K)) :
    K ≤ 1 ∧ (K = 1 ↔ a = ladder c) := by
  obtain ⟨w⟩ := weight_exists hc
  obtain ⟨hl,hu⟩ := w.lower hc ha hm ht 0
  refine ⟨hl.trans hu,?_,?_⟩
  · intro hk
    subst K
    have hh := w.zero_mass ha hm hc ht
    have hz (n : ℕ) : residual c a n = 0 := by
      cases n with
      | zero => simp
      | succ n =>
        have hy := mass_step c a n
        rwa [hh,hh,zero_add,eq_comm] at hy
    funext i
    exact (agree_until (c := c) (n := i) (ha.start.trans (ladder_zero c).symm)
      (fun j _ => (hz j).trans (ladder_residual c j).symm)).1
  · intro hh
    subst a
    have hu := w.probe_tendsto hc ht
    simp only [show w.probe (ladder c) = fun _ => 1 from funext w.probe_ladder] at hu
    exact tendsto_nhds_unique hu tendsto_const_nhds

/-- In every dimension the Delannoy sequence uniquely optimizes within
the all-equality class, even when that class permits multiplicities. -/
theorem rigidity_with_repetitions (hc : 0 < c) (ha : Admissible c a)
    (hy : ∀ i, yang c a i = 0) :
    ∃ K : ℝ, Tendsto (fun n => a n / ladder c n) atTop (𝓝 K) ∧
      K ≤ 1 ∧ (K = 1 ↔ a = ladder c) := by
  obtain ⟨K,ht⟩ := relative_convergence hc ha
  exact ⟨K,ht,when_mass_nonneg hc ha (mass_nonneg hc ha hy) ht⟩

theorem best_has_slack (hc : 0 < c) (hu : c < 1) {K : ℝ} (ha : Best c a K) :
    ∃ n, yang c a n < 0 := by
  obtain ⟨k,hk⟩ := (strict_at_odd_steps hc hu).exists
  obtain ⟨R,hR,hr⟩ := reference_law hc
  by_contra! h
  have hh (n : ℕ) := le_antisymm (ha.good.inequalities n) (h n)
  have he := (when_mass_nonneg hc ha.good (mass_nonneg hc ha.good hh)
    (law_ratio hc hR hr ha.limit)).1
  exact (not_le.mpr (hk.beats hc hr hR ha)) ((div_le_one hR).mp he)

#print axioms rigidity_with_repetitions
#print axioms best_has_slack
#print axioms Fold.mass_nonneg

end FlatContainers.Yang
end
