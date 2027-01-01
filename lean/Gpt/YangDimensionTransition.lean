import Gpt.YangDimensionReversal
import Gpt.YangDimensionPulse
import Gpt.YangDimensionRatio

/-!
Critical dimension for saturation of the Yang inequalities.
The admissible class permits repetitions. The counterexamples
are strictly increasing and relax exactly one inequality.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

open Set

def Improvement (c : ℝ) (n : ℕ) :=
  ∃ (a : ℕ → ℝ) (K : ℝ), Admissible c a ∧ StrictMono a ∧
    (∀ i < n, a i = ladder c i) ∧ yang c a n < 0 ∧
    (∀ i, i ≠ n → yang c a i = 0) ∧ 1 < K ∧
    Tendsto (fun i => a i / ladder c i) atTop (𝓝 K)

namespace Weight
open Pulse
variable (w : Weight c)

lemma initial (ha : Admissible c a)
    (hu : ∀ i < n, residual c a i = 0) (hn : 0 < n) :
    w.probe a n = 1 - w.p n * residual c a n := by
  have hh (k : ℕ) (hk : k < n) : w.probe a k = 1 := by
    induction k with
    | zero => rw [w.probe_zero,ha.start]
    | succ k ih => rw [w.probe_step,hu _ hk,mul_zero,sub_zero,ih (by omega)]
  cases n with
  | zero => omega
  | succ k => rw [w.probe_step,hh k (by omega)]

lemma stable (hu : ∀ i ≥ m+1, residual c a i = 0) :
    ∀ i ≥ m, w.probe a i = w.probe a m := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [w.probe_step,hu _ (by omega),mul_zero,sub_zero,ih]

theorem improve (hc : 0 < c) (hu : c < 1) (hn : 0 < n)
    (ht : w.price n < w.price (n+1)) : Improvement c n := by
  have he := w.reversal_condition hc ht
  have hh : ∀ᶠ b : ℝ in 𝓝 (endpoint c n),
      w.p n/w.p (n+1) < b ∧ ∀ i, 0 < jump (trial c n b) i :=
    (eventually_gt_nhds he).and (good_near hc hu hn)
  have he' : ∀ᶠ b : ℝ in 𝓝[<] (endpoint c n),
      b < endpoint c n ∧ w.p n/w.p (n+1) < b ∧ ∀ i, 0 < jump (trial c n b) i :=
    (show ∀ᶠ b in 𝓝[<] (endpoint c n), b < endpoint c n from self_mem_nhdsWithin).and
      (hh.filter_mono nhdsWithin_le_nhds)
  obtain ⟨b,hb,hb',hp⟩ := he'.exists
  have hx := lt_trans (div_pos (w.p_pos hn) (w.p_pos (Nat.succ_pos n))) hb'
  obtain ⟨ha,hs,hv,hz⟩ := admissible hc hu hn hx hb hp
  have h₀ : ∀ i < n, residual c (trial c n b) i = 0 := by
    intro i hi
    rw [residual_trial c hn]
    simp [drive,hi.ne,show i ≠ n+1 by omega]
  have hk := w.stable (m := n+1) (unchanged_tail c b hn)
  refine ⟨_,_,ha,hs,unchanged_head c b hn,hv,hz,?_,w.tail_limit hc hk⟩
  rw [w.probe_step,w.initial ha h₀ hn,residual_trial c hn,residual_trial c hn]
  simp only [drive,show n+1 ≠ n by omega,↓reduceIte]
  have hy : 0 < (n:ℝ)*depth c n b :=
    mul_pos (by positivity) (depth_pos hc hu hn hx hb)
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ (w.p_pos (Nat.succ_pos n))).mp hb') hy]

end Weight

/-- A fixed differing prefix forces a strictly smaller asymptotic ratio. -/
theorem rigidity (hc : 1 ≤ c) (ha : Admissible c a) {K : ℝ}
    (ht : Tendsto (fun n => a n / ladder c n) atTop (𝓝 K)) :
    K ≤ 1 ∧ (K = 1 ↔ a = ladder c) := by
  have hp := zero_lt_one.trans_le hc
  obtain ⟨w⟩ := weight_exists hp
  have he := w.probe_tendsto hp ht
  have hf : K ≤ 1 :=
    le_of_tendsto he (Eventually.of_forall fun i =>
      (w.remaining hp ha i).trans (w.cap_le_one hc ha i))
  refine ⟨hf,?_,?_⟩
  · intro hk
    funext i
    by_contra hn
    obtain ⟨h₁,h₂⟩ := w.finite_certificate hc ha (Nat.succ_pos i) ⟨i,Nat.le_succ i,hn⟩
    exact (lt_irrefl K) ((le_of_tendsto he (eventually_atTop.2 ⟨_,h₂⟩)).trans_lt
      (h₁.trans_eq hk.symm))
  · intro hx
    subst a
    rw [show w.probe (ladder c) = fun _ => 1 from funext w.probe_ladder] at he
    exact tendsto_nhds_unique he tendsto_const_nhds

theorem strict_at_odd_steps (hc : 0 < c) (hu : c < 1) :
    ∀ᶠ k : ℕ in atTop, Improvement c (2*k+1) := by
  obtain ⟨w⟩ := weight_exists hc
  filter_upwards [(w.parity hc hu).2] with k hk
  exact w.improve hc hu (Nat.succ_pos _) hk

/-- A sharp dimension criterion including a one-step instability statement.
The comparison uses limits relative to the explicit saturated sequence. -/
theorem critical_dimension {d : ℝ} (hd : 0 < d) :
    Admissible (4/d) (ladder (4/d)) ∧
    (∀ n, yang (4/d) (ladder (4/d)) n = 0) ∧
    (d ≤ 4 ↔ ∀ (a : ℕ → ℝ) (K : ℝ), Admissible (4/d) a →
      Tendsto (fun n => a n / ladder (4/d) n) atTop (𝓝 K) →
      K ≤ 1 ∧ (K = 1 ↔ a = ladder (4/d))) ∧
    (4 < d → ∀ᶠ k : ℕ in atTop, Improvement (4/d) (2*k+1)) := by
  have hc : 0 < 4/d := by positivity
  have h (hh : 4 < d) : ∀ᶠ k : ℕ in atTop, Improvement (4/d) (2*k+1) :=
    strict_at_odd_steps hc ((div_lt_one hd).2 hh)
  refine ⟨ladder_admissible hc, ladder_exact _, ⟨?_,?_⟩, h⟩
  · intro hh _ _ ha ht
    exact rigidity ((one_le_div hd).2 hh) ha ht
  · intro ht
    by_contra! hh
    obtain ⟨k,a,K,ha,_,_,_,_,hk,hl⟩ := (h hh).exists
    exact (not_le.mpr hk) (ht a K ha hl).1

#print axioms critical_dimension
#print axioms rigidity
#print axioms Weight.finite_certificate
#print axioms Weight.parity
#print axioms Weight.improve
#print axioms defect_identity

end FlatContainers.Yang
end
