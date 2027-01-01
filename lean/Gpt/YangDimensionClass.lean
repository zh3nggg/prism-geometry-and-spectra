import Gpt.YangDimensionPositive
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-!
Relax the divergence condition to obtain compactness in the topology of
coordinatewise convergence. Every positive limiting coefficient forces
divergence, so the extreme value found below belongs to the original class.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

structure Relaxed (c : ℝ) (a : ℕ → ℝ) : Prop where
  start : a 0 = 1
  mono : Monotone a
  inequalities : ∀ i, yang c a i ≤ 0

def domain (c : ℝ) := {a | Relaxed c a}

lemma relax (ha : Admissible c a) : Relaxed c a :=
  ⟨ha.start,ha.mono,ha.inequalities⟩

lemma Relaxed.pos (ha : Relaxed c a) (n : ℕ) : 0 < a n :=
  lt_of_lt_of_le (by rw [ha.start]; norm_num) (ha.mono (Nat.zero_le n))

lemma Relaxed.feasible (ha : Relaxed c a) : Feasible c a :=
  ⟨ha.pos,ha.inequalities⟩

lemma Relaxed.majorant (ha : Relaxed c a) (hc : 0 < c) (n : ℕ) :
    a n ≤ (2+c)^n := by
  induction n with
  | zero => rw [ha.start,pow_zero]
  | succ n ih =>
    have hh : prefixSum a (n+1) ≤ ↑(n+1:ℕ)*a n := by
      have ht := sum_le_sum (s := range (n+1)) (f := a) (g := fun _ => a n)
        fun i hi => ha.mono (Nat.lt_succ_iff.mp (mem_range.mp hi))
      rwa [sum_const,card_range,nsmul_eq_mul] at ht
    rw [pow_succ]
    have hp : (0:ℝ) < ↑(n+1:ℕ) := by positivity
    apply le_of_mul_le_mul_left _ hp
    apply (ha.feasible.upper hc (n+1)).trans
    have hr := hh.trans (mul_le_mul_of_nonneg_left ih hp.le)
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2+c by positivity)]

lemma continuous_yang (c : ℝ) (i : ℕ) :
    Continuous (fun a : ℕ → ℝ => yang c a i) := by
  unfold yang
  fun_prop

lemma continuous_normEnergy (c : ℝ) (i : ℕ) :
    Continuous (fun a : ℕ → ℝ => normEnergy c a i) := by
  unfold normEnergy energy prefixSum
  fun_prop

lemma domain_closed (c : ℝ) : IsClosed (domain c) := by
  let S := {a : ℕ → ℝ | a 0 = 1}
  let T := {a : ℕ → ℝ | ∀ i j, i ≤ j → a i ≤ a j}
  let U := {a : ℕ → ℝ | ∀ i, yang c a i ≤ 0}
  have eq : domain c = S ∩ T ∩ U := by
    ext a
    exact ⟨fun h => ⟨⟨h.start,fun _ _ hle => h.mono hle⟩,h.inequalities⟩,
      fun h => ⟨h.1.1,fun i j => h.1.2 i j,h.2⟩⟩
  rw [eq]
  refine IsClosed.inter (IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) ?_) ?_
  · unfold T
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  · unfold U
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_yang c i) continuous_const

theorem domain_compact (hc : 0 < c) : IsCompact (domain c) := by
  have hs : domain c ⊆ Set.Icc (0 : ℕ → ℝ) (fun n => (2+c)^n) := by
    intro a ha
    change Relaxed c a at ha
    exact ⟨fun i => (ha.pos i).le,ha.majorant hc⟩
  exact isCompact_Icc.of_isClosed_subset (domain_closed c) hs

theorem admissible_of_law (hc : 0 < c) (ha : Relaxed c a)
    (hx : 0 < x) (ht : law c a x) : Admissible c a := by
  refine ⟨ha.start,ha.mono,?_,ha.inequalities⟩
  have hb : Tendsto (fun n : ℕ => x/2*(n:ℝ)^(c/2)) atTop atTop :=
    ((tendsto_rpow_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (half_pos hx)
  apply tendsto_atTop_mono' atTop _ hb
  unfold law normalized at ht
  filter_upwards [ht.eventually (eventually_gt_nhds (half_lt_self hx)),
    eventually_gt_atTop 0] with n hn hn'
  exact ((lt_div_iff₀ (by positivity)).mp hn).le

lemma elementary_bound (hc : 0 < c) (ha : Relaxed c a) (hn : shift c < n)
    (ht : Tendsto (normEnergy c a) atTop (𝓝 x)) : x ≤ normEnergy c a n :=
  le_of_tendsto ht (eventually_atTop.2 ⟨n,fun _ => ha.feasible.order hc hn⟩)

end Energy

end FlatContainers.Yang
end
