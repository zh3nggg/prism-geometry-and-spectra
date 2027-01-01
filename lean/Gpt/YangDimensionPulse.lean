import Gpt.YangDimensionDrive

/-!
Prescribe two successive nonzero residuals, keeping the Yang
inequality strict at the first index only. The choice below avoids
square roots and gives strict monotonicity of the entire extension.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Pulse

def response (c : ℝ) (n : ℕ) (b : ℝ) := (2*n-c+b*n)/(n+1)

def depth (c : ℝ) (n : ℕ) (b : ℝ) :=
  (gap c n - b*gap c (n+1)) / (1 + b*response c n b)

def drive (c : ℝ) (n : ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  if k = n then n*depth c n b else
    if k = n+1 then -(b*(n*depth c n b)) else 0

def trial (c : ℝ) (n : ℕ) (b : ℝ) := solve c (drive c n b)

abbrev endpoint (c : ℝ) (n : ℕ) := gap c n / gap c (n+1)

variable {y b : ℝ}

lemma response_pos (hu : c < 1) (hn : 0 < n) (hb : 0 < b) : 0 < response c n b := by
  apply div_pos _ (by positivity)
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hu,he,mul_pos hb (zero_lt_one.trans_le he)]

lemma depth_pos (hc : 0 < c) (hu : c < 1) (hn : 0 < n)
    (hb : 0 < b) (h : b < endpoint c n) : 0 < depth c n b := by
  have hp := response_pos hu hn hb
  exact div_pos (sub_pos.mpr ((lt_div_iff₀ (gap_pos hc _)).mp h)) (by positivity)

lemma drive_zero (c : ℝ) (hn : 0 < n) (b : ℝ) : drive c n b 0 = 0 := by
  simp [drive,hn.ne]

lemma residual_trial (c : ℝ) (hn : 0 < n) (b : ℝ) (i : ℕ) :
    residual c (trial c n b) i = drive c n b i :=
  solves c _ (drive_zero c hn b) i

lemma trial_eq (hc : 0 < c) (n : ℕ) :
    trial c n (endpoint c n) = ladder c := by
  have he : depth c n (endpoint c n) = 0 := by
    rw [depth,endpoint,div_mul_cancel₀ _ (gap_pos hc _).ne',sub_self,zero_div]
  have hz : drive c n (endpoint c n) = 0 := by
    funext i
    simp [drive,he]
  rw [trial,hz,solve_flat]

lemma trial_continuous (hu : c < 1) (hn : 0 < n) (hb : 0 < b) (i : ℕ) :
    ContinuousAt (fun z => trial c n z i) b := by
  have he : ContinuousAt (response c n) b :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div_const _
  have hp := response_pos hu hn hb
  have hd : ContinuousAt (depth c n) b := by
    exact (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
      (continuousAt_const.add (continuousAt_id.mul he)) (show 1+b*response c n b ≠ 0 by positivity)
  apply solve_continuousAt
  intro j
  unfold drive
  by_cases h : j = n
  · simp only [h,↓reduceIte]
    exact continuousAt_const.mul hd
  by_cases h₁ : j = n+1
  · simp only [h₁,show n+1 ≠ n by omega,↓reduceIte]
    exact (continuousAt_id.mul (continuousAt_const.mul hd)).neg
  simp only [h,h₁,↓reduceIte]
  exact continuousAt_const

lemma unchanged_tail (c b : ℝ) (hn : 0 < n) :
    ∀ i ≥ n+2, residual c (trial c n b) i = 0 := by
  intro i hi
  rw [residual_trial c hn]
  simp [drive,show i ≠ n by omega,show i ≠ n+1 by omega]

lemma good_near (hc : 0 < c) (hu : c < 1) (hn : 0 < n) :
    ∀ᶠ z : ℝ in 𝓝 (endpoint c n), ∀ i, 0 < jump (trial c n z) i := by
  have hp : 0 < endpoint c n := div_pos (gap_pos hc _) (gap_pos hc _)
  have he (i : ℕ) :
      ContinuousAt (fun z => jump (trial c n z) i) (endpoint c n) := by
    cases i with
    | zero => exact trial_continuous hu hn hp 0
    | succ i => exact (trial_continuous hu hn hp _).sub (trial_continuous hu hn hp _)
  have hv : ∀ᶠ z : ℝ in 𝓝 (endpoint c n),
      ∀ i ∈ Set.Iic (n+2+1), 0 < jump (trial c n z) i := by
    apply (eventually_all_finite (Set.finite_Iic _)).2
    intro i _
    apply (he i).eventually
    apply eventually_gt_nhds
    change 0 < jump (trial c n (endpoint c n)) i
    rw [trial_eq hc,ladder_step]
    exact gap_pos hc _
  exact hv.mono fun z hz => positive_tail hc (unchanged_tail _ _ hn) hz

lemma unchanged_head (c b : ℝ) (hn : 0 < n) :
    ∀ i < n, trial c n b i = ladder c i := by
  intro i hi
  refine (agree_until (c := c) (a := trial c n b) (b := ladder c)
    (n := i) (by simp [trial]) ?_).1
  intro j hj
  rw [residual_trial c hn,ladder_residual]
  simp [drive,show j ≠ n by omega,show j ≠ n+1 by omega]

lemma new_level (c b : ℝ) (hn : 0 < n) :
    trial c n b n = ladder c n - depth c n b := by
  have he : prefixSum (trial c n b) n = prefixSum (ladder c) n :=
    sum_congr rfl fun i hi => unchanged_head c b hn i (mem_range.mp hi)
  have h := residual_trial c hn b n
  have hr := ladder_residual c n
  unfold residual at h hr
  rw [he,unchanged_head c b hn (n-1) (by omega)] at h
  simp only [drive,↓reduceIte] at h
  apply mul_left_cancel₀ (show (↑n:ℝ) ≠ 0 by positivity)
  linarith only [h,hr]

lemma first_gap (c b : ℝ) (hn : 0 < n) :
    jump (trial c n b) n = gap c n - depth c n b := by
  rw [← ladder_step]
  rcases n with _|k
  · omega
  rw [jump,jump, new_level c b hn, unchanged_head c b hn k (by omega)]
  ring

lemma second_gap (c b : ℝ) (hn : 0 < n) :
    jump (trial c n b) (n+1) =
      gap c (n+1) + response c n b * depth c n b := by
  have h := difference c (trial c n b) n
  have hr := difference c (ladder c) n
  rw [ladder_residual,ladder_residual,ladder_step,ladder_step] at hr
  rw [residual_trial c hn,residual_trial c hn,new_level c b hn,first_gap c b hn] at h
  simp only [drive,show n+1 ≠ n by omega,↓reduceIte] at h
  apply mul_left_cancel₀ (show (↑n:ℝ)+1 ≠ 0 by positivity)
  have he : (n+1)*response c n b = 2*n-c+b*n :=
    mul_div_cancel₀ _ (by positivity)
  linarith only [h,hr,congrArg (fun y => y * depth c n b) he]

lemma closes (hu : c < 1) (hn : 0 < n) (hb : 0 < b) :
    jump (trial c n b) n = b * jump (trial c n b) (n+1) := by
  have hp := response_pos hu hn hb
  have he : depth c n b * (1+b*response c n b) = gap c n - b*gap c (n+1) :=
    div_mul_cancel₀ _ (by positivity)
  rw [first_gap c b hn,second_gap c b hn]
  linarith only [he]

lemma all_steps (hu : c < 1) (hn : 0 < n) (hb : 0 < b) (i : ℕ) :
    yang c (trial c n b) i =
      if i=n then -(jump (trial c n b) n * (n*depth c n b)) else 0 := by
  induction i with
  | zero => simp [hn.ne]
  | succ i ih =>
    rw [yang_succ,ih,residual_trial c hn]
    by_cases h : i = n
    · subst i
      rw [closes hu hn hb]
      simp only [drive,show n+1 ≠ n by omega,↓reduceIte]
      ring
    by_cases ht : i+1 = n
    · simp [drive,h,ht]
    simp [drive,h,ht]

lemma admissible (hc : 0 < c) (hu : c < 1) (hn : 0 < n)
    (hb : 0 < b) (h : b < endpoint c n)
    (hp : ∀ i, 0 < jump (trial c n b) i) :
    Admissible c (trial c n b) ∧ StrictMono (trial c n b) ∧
    yang c (trial c n b) n < 0 ∧ ∀ i, i ≠ n → yang c (trial c n b) i = 0 := by
  have hm : StrictMono (trial c n b) :=
    strictMono_nat_of_lt_succ fun i => sub_pos.mp (hp (i+1))
  have hv : yang c (trial c n b) n < 0 := by
    simp only [all_steps hu hn hb,↓reduceIte]
    have hd := depth_pos hc hu hn hb h
    exact neg_neg_of_pos (mul_pos (hp _) (by positivity))
  have hz : ∀ i, i ≠ n → yang c (trial c n b) i = 0 := by
    intro i hi
    simp [all_steps hu hn hb,hi]
  refine ⟨⟨rfl,hm.monotone,equal_outside hc (unchanged_tail _ _ hn) hp,?_⟩,hm,hv,hz⟩
  intro i
  by_cases hi : i = n
  · exact hi.symm ▸ hv.le
  exact (hz i hi).le

end Pulse

end FlatContainers.Yang
end
