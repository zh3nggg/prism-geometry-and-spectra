import Gpt.FlatDomainPhaseMid
import Gpt.FlatDomainPhaseHigh
import Mathlib.Tactic.IntervalCases

/-!
Comparison at every energy and blocks of simultaneous indices. The low
window accepts just one Euclidean comparison ladder for each tested
prefix. There is no assumption on a common twist realizing that prefix.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset

def Discrete (Y : Ladder) := ∀ E : ℝ, 4 < E → ∀ s : ℝ, 0.97 ≤ s →
  Y.moment s E < weyl.moment s E

def Small (L : Ladder) := ∀ k : ℕ, 1 ≤ k → k ≤ 11 → L.z (k-1) ≤ 49 →
  ∃ Y : Ladder, (∀ i < k, Y.z i ≤ L.z i) ∧ Discrete Y

def classic (s E : ℝ) := E^(s+1)/(4*(s+1))

structure Comparison (L : Ladder) : Prop where
  prefix_bound : ∀ k : ℕ, 12 ≤ k →
    2*k*(k+1:ℝ)+0.15*k*√(k:ℝ) ≤ L.pre k
  strict : Discrete L
  riesz : ∀ E : ℝ, 0 < E → ∀ s : ℝ, 0.97 ≤ s →
    L.moment s E ≤ weyl.moment s E ∧ weyl.moment s E < classic s E
  families : ∀ N : ℕ, 2^20 ≤ N → ∃ A : Finset ℕ, Blocks L N A ⌈√(N:ℝ)/512⌉₊

lemma classic_step {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    4*(s+1)*x^s < (x+4)^(s+1)-x^(s+1) := by
  rcases hx.eq_or_lt with rfl|hx
  · rw [Real.zero_rpow hs.ne',Real.zero_rpow (by positivity : s+1 ≠ 0),mul_zero,sub_zero]
    positivity
  have hp : 0 < 4/x := by positivity
  have hh := one_add_mul_self_lt_rpow_one_add (by linarith : -1 ≤ 4/x) hp.ne'
    (show 1 < s+1 by linarith)
  have he := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hx (s+1))
  rw [← Real.mul_rpow (by positivity) hx.le,show (1+4/x)*x=x+4 by field_simp] at he
  rw [Real.rpow_add hx,Real.rpow_one] at he ⊢
  linarith only [he,
    show (s+1)*(4/x)*(x^s*x)=4*(s+1)*x^s by field_simp]

theorem weyl_classic {E s : ℝ} (he : 0 < E) (hs : 0 < s) :
    weyl.moment s E < classic s E := by
  unfold classic
  rw [lt_div_iff₀ (by positivity : 0 < 4*(s+1)),mul_comm]
  by_cases hn : weyl.n E = 0
  · simp [Ladder.moment,Ladder.act,hn,Real.rpow_pos_of_pos he]
  let f (i : ℕ) := (E-4*(i:ℝ))^(s+1)
  have hh (i : ℕ) (hi : i ∈ range (weyl.n E)) :
      4*(s+1)*weyl.gap E i^s < f i-f (i+1) := by
    have hg := classic_step (weyl.gap_mem (mem_range.mp hi)).1 hs
    unfold f
    push_cast
    rw [show E-4*(i:ℝ)=weyl.gap E i+4 by unfold Ladder.gap; rw [weyl_z]; ring]
    exact hg
  have ht := sum_lt_sum_of_nonempty (show (range (weyl.n E)).Nonempty from ⟨0,mem_range.mpr (Nat.pos_of_ne_zero hn)⟩) hh
  rw [← mul_sum,sum_range_sub'] at ht
  have hf : 0 ≤ f (weyl.n E) := Real.rpow_nonneg
    (by linarith only [(weyl_n he.le).1]) _
  exact ht.trans_le ((sub_le_self _ hf).trans_eq (by simp [f]))

namespace Ladder
variable {L Y : Ladder} {E s : ℝ}

lemma at_zero (h : L.n E = 0) : L.moment s E = 0 := by simp [moment,act,h]

lemma moment_pos (L : Ladder) (E s : ℝ) : 0 ≤ L.moment s E :=
  sum_nonneg fun _ hi => Real.rpow_nonneg (L.gap_mem (mem_range.mp hi)).1 _

lemma term (L : Ladder) (he : L.z 0 ≤ E) (s : ℝ) :
    (E-L.z 0)^s ≤ L.moment s E :=
  single_le_sum (f:=fun i => (L.gap E i)^s)
    (fun _ hi => Real.rpow_nonneg (L.gap_mem (mem_range.mp hi)).1 _)
    (mem_range.mpr (L.lt_n.mpr he))

lemma via (hy : ∀ i < L.n E, Y.z i ≤ L.z i) (hs : 0 ≤ s) :
    L.moment s E ≤ Y.moment s E := by
  have hn : L.n E ≤ Y.n E := by
    by_contra! h
    exact (Y.edge E).not_ge ((hy _ h).trans (L.lt_n.mp h))
  refine (sum_le_sum (s:=range (L.n E)) (f:=fun i => (L.gap E i)^s)
    (g:=fun i => (Y.gap E i)^s) ?_).trans ?_
  · intro i hi
    exact Real.rpow_le_rpow (L.gap_mem (mem_range.mp hi)).1
      (sub_le_sub_left (hy _ (mem_range.mp hi)) E) hs
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ hi _ =>
      Real.rpow_nonneg (Y.gap_mem (mem_range.mp hi)).1 _

end Ladder

lemma weyl_exact (k : ℕ) : weyl.mean (4*k) = k*(4*k:ℝ)-2*k*(k+1:ℝ) := by
  have hn : weyl.n (4*k) = k := by
    apply le_antisymm
    · exact weyl.n_le.mpr (by rw [weyl_z]; linarith)
    by_contra! h
    have hh : (weyl.n (4*k):ℝ)+1 ≤ k := by exact_mod_cast h
    linarith only [(weyl_n (by positivity : 0 ≤ 4*(k:ℝ))).2,hh]
  rw [Ladder.mean,Ladder.bill,hn,weyl_pre]

lemma Discrete.first {Y : Ladder} (hy : Discrete Y) : 4 < Y.z 0 := by
  by_contra! h
  have hh := hy 8 (by norm_num) 1 (by norm_num)
  rw [Ladder.moment_one,Ladder.moment_one,
    show (8:ℝ) = 4*((2:ℕ):ℝ) by norm_num,weyl_exact] at hh
  have hb := Y.best (4*((2:ℕ):ℝ)) 1
  rw [Ladder.bill,Ladder.pre_step,Ladder.pre_zero] at hb
  norm_num at hb hh
  linarith only [hh,hb,h]

lemma Discrete.pre {Y : Ladder} (hy : Discrete Y) (k : ℕ) :
    2*k*(k+1:ℝ) ≤ Y.pre k := by
  by_cases hk : k ≤ 1
  · interval_cases k
    · simp [Ladder.pre_zero]
    rw [Ladder.pre_step,Ladder.pre_zero]
    norm_num
    linarith only [hy.first]
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hh := hy (4*k) (by linarith) 1 (by norm_num)
  rw [Ladder.moment_one,Ladder.moment_one,weyl_exact] at hh
  have hb := Y.best (4*k) k
  rw [Ladder.bill] at hb
  linarith only [hb,hh]

namespace Small
variable {L : Ladder}

lemma first (h : Small L) : 4 < L.z 0 := by
  by_cases ht : L.z 0 ≤ 49
  · obtain ⟨Y,hy,hY⟩ := h 1 le_rfl (by omega) ht
    exact hY.first.trans_le (hy 0 (by decide))
  linarith

lemma low (h : Small L) (k : ℕ) (hk : k ≤ 11) : 2*k*(k+1:ℝ) ≤ L.pre k := by
  induction k with
  | zero => simp [Ladder.pre_zero]
  | succ k ih =>
    by_cases hz : L.z k ≤ 49
    · obtain ⟨Y,hy,hY⟩ := h (k+1) (by omega) hk hz
      exact (hY.pre _).trans (sum_le_sum (fun i hi => hy i (mem_range.mp hi)))
    have hh : (k:ℝ) ≤ 10 := by exact_mod_cast (show k ≤ 10 by omega)
    rw [Ladder.pre_step]
    push_cast
    linarith only [ih (by omega),hh,hz]

end Small

namespace Bridge
variable {L : Ladder} {D : ℝ → ℝ} {ρ : ℝ} (b : Bridge L D ρ)
include b

theorem below_one (h : Small L) {s E : ℝ} (he : 4 < E) (hs : 0.97 ≤ s) (hs' : s ≤ 1) :
    L.moment s E < weyl.moment s E := by
  have g := b.base h.low
  by_cases hk₀ : L.n E = 0
  · rw [Ladder.at_zero hk₀]
    have hw : weyl.z 0 < E := by simpa [weyl_z] using he
    exact (Real.rpow_pos_of_pos (sub_pos.mpr hw) s).trans_le (weyl.term hw.le s)
  by_cases hk : 1000 ≤ L.n E
  · exact (g.large (Or.inr hk)).order b g hs hs'
  by_cases hl : L.n E ≤ 11
  · by_cases hz : L.z (L.n E-1) ≤ 49
    · obtain ⟨Y,hy,hY⟩ := h (L.n E) (by omega) hl hz
      exact (Ladder.via hy (by linarith : 0 ≤ s)).trans_lt (hY E he s hs)
    apply finite_comparison he.le hs hs' (by omega)
    generalize hn : L.n E = k at *
    cases k with
    | zero => omega
    | succ k =>
      have hh : (k:ℝ) ≤ 10 := by exact_mod_cast (show k ≤ 10 by omega)
      have ht := mul_le_mul_of_nonneg_left
        (show 0.022*((k:ℝ)+1)+0.1 ≤ 0.35 by linarith) (by positivity : 0 ≤ (k:ℝ)+1)
      rw [Ladder.pre_step]
      push_cast
      change ¬L.z k ≤ 49 at hz
      linarith only [h.low k (by omega),ht,hh,hz]
  apply finite_comparison he.le hs hs' (by omega)
  have hh : 12 ≤ L.n E := by omega
  linarith only [b.reserve_pre _ hh,mul_le_mul_of_nonneg_left
    (reserve_mid hh (by omega)).le (Nat.cast_nonneg (α:=ℝ) (L.n E))]

theorem conclusion (h : Small L) : Comparison L := by
  have g := b.base h.low
  have hd : Discrete L := by
    intro E he s hs
    rcases le_total s 1 with hs'|hs'
    · exact b.below_one h he hs hs'
    have hh := b.below_one h he (s:=1) (by norm_num) le_rfl
    rw [Ladder.moment_one,Ladder.moment_one] at hh
    exact Ladder.large_powers (by linarith) hs' (fun t ht => g.first t ht.1) hh
  refine ⟨b.sum,hd,?_,fun N hn => blocks (g.growth b) g.first hn⟩
  intro E he s hs
  refine ⟨?_,weyl_classic he (by linarith)⟩
  rcases le_or_gt E 4 with hE|hE
  · have hh : L.n E = 0 := Nat.eq_zero_of_le_zero (L.n_le.mpr (hE.trans_lt h.first))
    rw [Ladder.at_zero hh]
    exact weyl.moment_pos _ _
  exact (hd E hE s hs).le

end Bridge
end FlatContainers.Phase

#print axioms FlatContainers.Phase.Bridge.conclusion

