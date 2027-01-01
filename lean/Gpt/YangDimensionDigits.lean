import Gpt.YangDimensionFive

/-!
Both decimal enclosures in one statement. The quantified competitor
is not required to be ordered or positive.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Arithmetic
namespace Five

open Energy Certificate

variable {K u : ℝ}

set_option maxRecDepth 4096 in
theorem certified :
    ∃ (a : ℕ → ℝ) (K u : ℝ), StrictMono a ∧
      Realization.Member 5 a ∧ Weyl 5 a K ∧
      (∀ b : ℕ → ℝ, b 0 = 1 → (∀ n, yang (4/5) b n ≤ 0) →
        ∃ L, Weyl 5 b L ∧ L ≤ K ∧ (L = K ↔ b = a)) ∧
      TopSum 5 400 u ∧ 4667.832780505 < u ∧ u < 4667.832780599 ∧
      1.48716097 < K ∧ K < 1.48716668 := by
  have hc : (0:ℝ) < 4/5 := by norm_num
  have hd : (0:ℝ) < 5 := by norm_num
  obtain ⟨a,K,ha⟩ := best_exists hc
  obtain ⟨b,hb⟩ := leader_exists hc 400
  obtain ⟨hl,hu⟩ := sum_bounds hb
  refine ⟨a,K,prefixSum b 400,ha.strict hc,(Realization.member_iff hd).mpr ha.good,
    to_weyl ha.limit,?_,finite_sum hd (by decide) hb,hl,hu,limit_bounds ha⟩
  intro v hv hy
  have he : Raw (4/5) v := ⟨hv,hy⟩
  obtain ⟨L,_,ht⟩ := universal_law hc (he.feasible hc)
  refine ⟨L,to_weyl ht,ha.extremal.greatest v he L ht,?_,?_⟩
  · intro h
    subst L
    exact ha.extremal.unique hc he ht
  intro h
  subst v
  exact tendsto_nhds_unique ht ha.limit

#print axioms certified
#print axioms entries_ok
#print axioms upper_ok
#print axioms energy_ok
#print axioms limit_bounds
#print axioms sum_bounds

end Five
end Arithmetic

end FlatContainers.Yang
end
