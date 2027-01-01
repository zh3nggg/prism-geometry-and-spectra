import Gpt.YangDimensionAccuracy
import Gpt.YangDimensionRealization
import Gpt.YangDimensionIsolated

/-!
The certificates over genuinely finite lists. Only entries 0 to
N - 1 occur in the constraints and objective, including when N = 1.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy Realization FlatContainers.Riesz.Reconstruction

variable {N : ℕ} {d K : ℝ}

/-- u is the largest prefix sum under the finite Yang constraints. -/
def TopSum (d : ℝ) (N : ℕ) (u : ℝ) :=
  ∃ a : ℕ → ℝ, a 0 = 1 ∧ Prefix d a (N-1) ∧ u = prefixSum a N ∧
    ∀ b : ℕ → ℝ, b 0 = 1 → Prefix d b (N-1) → prefixSum b N ≤ u

def floor (d : ℝ) (N : ℕ) (u : ℝ) :=
  (1+2/d)*(u/(N*((N:ℝ)+1)^(2/d)))

lemma finite_sum (hd : 0 < d) (hn : 0 < N) (ha : Leader (4/d) N a) :
    TopSum d N (prefixSum a N) := by
  refine ⟨a,ha.good.start,?_,rfl,?_⟩
  · exact ⟨ha.good.pos 0,fun _ _ hij _ => ha.good.mono hij,
      fun i _ => (scan_iff hd).mpr ha.good.inequalities i⟩
  intro b h₀ hb
  obtain ⟨u,⟨hs,he⟩,hf⟩ := (finite_exact hd).mp hb
  have hh : Member d u := ⟨(he 0 (Nat.zero_le _)).trans h₀,hs,hf⟩
  have hm := ha.maximum u (relax ((member_iff hd).mp hh))
  have hz : prefixSum u N = prefixSum b N := by
    refine sum_congr rfl fun i hi => he i ?_
    have hi' := mem_range.mp hi
    omega
  unfold readout at hm
  rw [hz,div_le_div_iff_of_pos_right (by positivity)] at hm
  exact hm

lemma convert_floor (d : ℝ) (N : ℕ) (a : ℕ → ℝ) :
    floor d N (prefixSum a N) = estimate (4/d) a N := by
  rw [floor,estimate,readout,show (2+4/d)/2 = (1:ℝ)+2/d by ring,
    show (4:ℝ)/d/2 = 2/d by ring]

/-- At every supercritical dimension a finite prefix-sum problem
approximates the optimal coefficient to relative width at most 4/N. -/
theorem finite_accuracy (h : 4 ≤ d) :
    ∃ (a : ℕ → ℝ) (K : ℝ) (U : ℕ → ℝ), Member d a ∧ Weyl d a K ∧
      (∀ b, Member d b → ∀ L, Weyl d b L → L ≤ K) ∧
      (∀ n, 0 < n → TopSum d n (U n)) ∧
      (∀ m n, 0 < m → m < n → floor d m (U m) < floor d n (U n)) ∧
      (∀ n, 0 < n → 0 < floor d n (U n) ∧ floor d n (U n) < K ∧
        K^2 ≤ loss (4/d) n * floor d n (U n)^2 ∧
        K ≤ (1+4/(n:ℝ))*floor d n (U n)) ∧
      Tendsto (fun n => floor d n (U n)) atTop (𝓝 K) := by
  have hd : 0 < d := by linarith
  have hc : 0 < 4/d := by positivity
  obtain ⟨a,K,ha⟩ := best_exists hc
  obtain ⟨F,hf,hg,hi,ht⟩ := effective hc ((div_le_one hd).mpr h) ha
  refine ⟨a,K,fun n => prefixSum (F n) n,(member_iff hd).mpr ha.good,to_weyl ha.limit,?_,
    fun i hi' => finite_sum hd hi' (hf i),?_,?_,?_⟩
  · intro b hb L hl
    exact ha.greatest b (relax ((member_iff hd).mp hb)) L (of_weyl hl)
  · simpa only [convert_floor] using hg
  · simpa only [convert_floor] using hi
  simpa only [convert_floor] using ht

#print axioms finite_accuracy
#print axioms finite_sum

end Certificate

end FlatContainers.Yang
end
