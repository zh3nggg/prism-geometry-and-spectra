import Gpt.YangDimensionSharp
import Gpt.YangDimensionFinite

/-!
Explicit enclosures of the best coefficient. At length 400 the
finite optimization error costs at most 1/80000, before numerical error.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Certificate

open Energy

variable {N : ℕ} {u K s : ℝ}

def fastFloor (d : ℝ) (N : ℕ) (u : ℝ) :=
  guess (4/d) N u/buffer N

lemma combine (hn : 0 < N) : buffer N * extra N ≤ 1 + 2/(N:ℝ)^2 := by
  have hh : (1:ℝ) ≤ N := by exact_mod_cast hn
  rw [buffer,extra]
  field_simp
  nlinarith only [hh]

theorem fast_interval (hc : 0 < c) (hu : c ≤ 1) (ha : Best c a K)
    (hn : 0 < N) (hb : Leader c N b) :
    0 < guess c N (prefixSum b N)/buffer N ∧
    guess c N (prefixSum b N)/buffer N ≤ K ∧
    K ≤ guess c N (prefixSum b N)*extra N ∧
    K ≤ (1+2/(N:ℝ)^2)*(guess c N (prefixSum b N)/buffer N) := by
  have hz := buffer_pos N
  have hp := power_pos hn c
  have hv := prefix_pos hb.good.pos hn
  have h₀ : 0 < guess c N (prefixSum b N)/buffer N := by
    unfold guess
    positivity
  have h₁ := fast_lower hc hu ha hb.good hn
  have h₂ : K ≤ guess c N (prefixSum b N)*extra N := by
    refine le_trans (fast_upper hc hu ha hn) ?_
    have he := hb.maximum a (relax ha.good)
    rw [readout,readout,div_le_div_iff_of_pos_right (by positivity)] at he
    unfold guess extra
    gcongr
  refine ⟨h₀,h₁,h₂,h₂.trans ?_⟩
  convert! mul_le_mul_of_nonneg_right (combine hn) h₀.le using 1
  field_simp

theorem finite_quadratic {d : ℝ} (hd : 4 ≤ d) :
    ∃ (a : ℕ → ℝ) (K : ℝ) (U : ℕ → ℝ), Realization.Member d a ∧ StrictMono a ∧
      Weyl d a K ∧ (∀ b, Realization.Member d b → ∀ L, Weyl d b L → L ≤ K) ∧
      ∀ n : ℕ, 0 < n → TopSum d n (U n) ∧
        0 < fastFloor d n (U n) ∧ fastFloor d n (U n) ≤ K ∧
        K ≤ guess (4/d) n (U n) * extra n ∧
        K ≤ (1+2/(n:ℝ)^2)*fastFloor d n (U n) := by
  have hp : 0 < d := by linarith
  have hc : 0 < 4/d := by positivity
  obtain ⟨a,K,ha⟩ := best_exists hc
  choose b hb using (leader_exists hc)
  refine ⟨a,K,fun n => prefixSum (b n) n,(Realization.member_iff hp).mpr ha.good,
    ha.strict hc,to_weyl ha.limit,?_,?_⟩
  · intro v hv L hl
    exact ha.greatest _ (relax ((Realization.member_iff hp).mp hv)) _ (Realization.of_weyl hl)
  intro n hn
  exact ⟨finite_sum hp hn (hb n),fast_interval hc ((div_le_one hp).mpr hd) ha hn (hb n)⟩

#print axioms finite_quadratic
#print axioms sharp_prefix
#print axioms fast_lower
#print axioms fast_upper

end Certificate

end FlatContainers.Yang
end
