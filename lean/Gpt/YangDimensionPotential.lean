import Gpt.YangDimensionWeight

/-!
A finite weighted average reads off the asymptotic loss. Its change over a
single step is exactly the signed residual times the adjoint weight.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Weight

variable (w : Weight c)

def p (n : ℕ) := w.q n / n

def probe (a : ℕ → ℝ) (n : ℕ) :=
  (w.q n + w.q (n+1))*prefixSum a n + w.q n * a n

lemma p_pos (hn : 0 < n) : 0 < w.p n :=
  div_pos (w.pos n) (by positivity)

lemma q_eq (hn : 0 < n) : w.q n = n*w.p n :=
  (mul_div_cancel₀ _ (by positivity)).symm

lemma p_relation (n : ℕ) : w.q n - w.q (n+2) = (2+c)*w.p (n+1) := by
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  rw [w.relation,w.q_eq (Nat.succ_pos n)]
  push_cast
  ring

@[simp] lemma probe_zero (a : ℕ → ℝ) : w.probe a 0 = a 0 := by
  simp [probe,prefixSum,w.start]

theorem probe_step (a : ℕ → ℝ) (n : ℕ) :
    w.probe a (n+1) = w.probe a n - w.p (n+1) * residual c a (n+1) := by
  rw [probe,probe,prefixSum_succ,residual,prefixSum_succ,Nat.add_sub_cancel]
  have h := w.p_relation n
  have he := w.q_eq (Nat.succ_pos n)
  push_cast at he ⊢
  linarith only [congrArg (fun y => y * (prefixSum a n + a n)) h,
    congrArg (fun y => y * (a (n+1) + a n)) he]

@[simp] theorem probe_ladder (n : ℕ) : w.probe (ladder c) n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [w.probe_step,ih,ladder_residual,mul_zero,sub_zero]

def price (n : ℕ) := w.p n / gap c n

lemma price_pos (hc : 0 < c) (hn : 0 < n) :
    0 < w.price n := div_pos (w.p_pos hn) (gap_pos hc n)

theorem drop_price (hc : 0 < c) (hn : 0 < n) (ht : 0 ≤ tilt c n) :
    w.price (n+1) < w.price n := by
  rw [price,price,div_lt_div_iff₀ (gap_pos hc _) (gap_pos hc _)]
  have hh := w.drop n
  rw [w.q_eq hn,w.q_eq (Nat.succ_pos n)] at hh
  unfold tilt at ht
  push_cast at hh
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n+1 by positivity)
  linarith only [mul_lt_mul_of_pos_right hh (gap_pos hc n),
    mul_nonneg ht (w.p_pos hn).le]

def cap (a : ℕ → ℝ) (n : ℕ) :=
  w.probe a n + w.price (n+1) * deviation c (ladder c) a n

lemma advance (hc : 0 < c) (a : ℕ → ℝ) (n : ℕ) :
    w.cap a n =
    w.probe a (n+1) + w.price (n+1) * deviation c (ladder c) a (n+1) := by
  rw [cap, w.probe_step, deviation_succ, ladder_step, mul_add (w.price _),
      ← mul_assoc (w.price _)]
  rw [show w.price (n+1)*gap c (n+1) = w.p (n+1)
        from div_mul_cancel₀ _ (gap_pos hc _).ne']
  ring

lemma remaining (hc : 0 < c) (ha : Admissible c a) (n : ℕ) :
    w.probe a n ≤ w.cap a n := by
  apply le_add_of_nonneg_right
  have hh : 0 ≤ deviation c (ladder c) a n := by
    rcases n with _|k
    · simp
    · exact (tangent hc (ladder_residual c) (ladder_pos hc) (ladder_zero c) ha
        (Nat.succ_pos k)).1
  exact mul_nonneg (w.price_pos hc (Nat.succ_pos n)).le hh

theorem cap_antitone (hc : 1 ≤ c) (ha : Admissible c a) : Antitone (w.cap a) := by
  have hp := zero_lt_one.trans_le hc
  apply antitone_nat_of_succ_le
  intro n
  nth_rw 1 [w.advance hp a n]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (w.drop_price hp (Nat.succ_pos n) (tilt_nonneg hc _)).le
    (tangent hp (ladder_residual c) (ladder_pos hp) (ladder_zero c) ha (Nat.succ_pos n)).1) _

lemma cap_le_one (hc : 1 ≤ c) (ha : Admissible c a) (n : ℕ) :
    w.cap a n ≤ 1 := by
  have hh := w.cap_antitone hc ha (Nat.zero_le n)
  simpa only [cap,deviation_zero,mul_zero,add_zero,probe_zero,ha.start] using hh

theorem finite_certificate (hc : 1 ≤ c) (ha : Admissible c a) (hn : 0 < n)
    (hi : ∃ i ≤ n, a i ≠ ladder c i) :
    w.cap a n < 1 ∧ ∀ m ≥ n, w.probe a m ≤ w.cap a n := by
  have hp := zero_lt_one.trans_le hc
  refine ⟨?_,fun m hm => (w.remaining hp ha m).trans (w.cap_antitone hc ha hm)⟩
  rcases n with _|k
  · omega
  have hh := tangent hp (ladder_residual c) (ladder_pos hp) (ladder_zero c) ha hn
  obtain ⟨i,hi,hne⟩ := hi
  have ht := lt_of_le_of_ne hh.1 (fun h => hne (hh.2 h.symm i hi))
  apply lt_of_lt_of_le _ (w.cap_le_one hc ha k)
  rw [w.advance hp a k]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (w.drop_price hp hn (tilt_nonneg hc _)) ht) _

end Weight

end FlatContainers.Yang
end
