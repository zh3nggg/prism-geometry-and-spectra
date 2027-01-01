import Gpt.FlatDomainRowsMatrix
import Gpt.FlatDomainOddGeometry

/-!
A positive off-level entry forces strictness of every Yang
inequality at a level between its two ends.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

def Passage (d : ℝ) (a : ℕ → ℝ) (i j : ℕ) :=
  ∀ n, a i < a n → a n < a j → ∑ k ∈ Finset.range n, poly d (a k) (a n) < 0

namespace Data
variable (M : Data d a)

lemma strict_row (h : Monotone a) (hi : a i < a n) (hj : a n < a j) (hp : 0 < M.C i j) :
    poly d (a i) (a n) < ∑ k ∈ Finset.range n, M.term n i k := by
  have hi' : i < n := lt_of_not_ge (fun he => hi.not_ge (h he))
  have hj' : n < j := lt_of_not_ge (fun he => hj.not_ge (h he))
  have hh : (a n-a i)^2*((a j-a i)*M.C i j) <
      (a n-a i)*((a j-a i)^2*M.C i j)+M.term n i j := by
    rw [term,ite_eq_right (not_lt.mpr hj'.le)]
    have he := mul_pos (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj))
      (mul_pos (sub_pos.mpr (hi.trans hj)) hp)
    linarith only [he]
  have hc : HasSum (M.term n i) (∑ k ∈ Finset.range n, M.term n i k) := by
    refine hasSum_sum_of_ne_finset_zero (fun k hk => ?_)
    rw [term,ite_eq_right (by simpa using hk)]
  obtain ⟨t,ht,ht'⟩ := M.second i
  have h₀ := hasSum_lt (M.point h hi') hh ((M.first i).mul_left ((a n-a i)^2))
    ((ht.mul_left (a n-a i)).add hc)
  unfold poly
  linarith only [h₀,mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hi.le)]

theorem required (h : Monotone a) (hp : 0 < M.C i j) : Passage d a i j := by
  intro n hi hj
  have hi' : i < n := lt_of_not_ge (fun he => hi.not_ge (h he))
  apply lt_of_lt_of_eq _ (M.cancel n)
  exact Finset.sum_lt_sum (fun k hk => M.row h (Finset.mem_range.mp hk))
    ⟨i,Finset.mem_range.mpr hi',M.strict_row h hi hj hp⟩

end Data
end FlatContainers.Riesz.Reconstruction
end


/-!
The common-mean construction uses every permitted edge. Hence
one exact matrix has maximal support simultaneously at all pairs
of unequal levels.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

namespace Layers
variable (B : Layers d)

lemma strict_cap (hn : 0 < n) : d*B.root n < (d+4)*B.x n := by
  by_contra! h
  have hh : 0 < B.P n (B.root n) := by
    refine Finset.sum_pos (fun i hi => mul_pos (B.count i) ?_)
      ⟨0,Finset.mem_range.mpr hn⟩
    have hu := B.rise (Finset.mem_range.mp hi)
    exact mul_pos (sub_pos.mpr (hu.trans_le (B.floor n)))
      (sub_pos.mpr (lt_of_lt_of_le (mul_lt_mul_of_pos_left hu (by linarith only [B.dim])) h))
  exact hh.ne' (B.zero n)

lemma share_pos (hn : 0 < n) : 0 < B.share n := by
  apply div_pos _ (sub_pos.mpr (B.high n))
  apply sub_pos.mpr
  rcases (B.floor n).eq_or_lt with he|he
  · exact he.symm.trans_lt (B.high n)
  have hh : B.P (n+1) (B.root n) < 0 := by
    rw [B.nextP,B.zero,zero_add]
    exact mul_neg_of_pos_of_neg (B.count n) (mul_neg_of_pos_of_neg
      (sub_pos.mpr he) (sub_neg.mpr (B.strict_cap hn)))
  refine lt_of_le_of_ne (B.increasing n) (fun h => ?_)
  rw [h,B.zero] at hh
  exact lt_irrefl _ hh

lemma keeps (hn : B.P n (B.x n) < 0) : B.share n < 1 := by
  have hh : B.x n < B.root n := by
    apply lt_of_le_of_ne (B.floor n)
    intro he
    rw [he,B.zero] at hn
    exact lt_irrefl _ hn
  rw [share,div_lt_iff₀ (sub_pos.mpr (B.high n))]
  linarith only [hh]

lemma residual (hi : i < n) (hy : ∀ k, i < k → k < n → B.P k (B.x k) < 0) :
    0 < B.rest i n := by
  change i+1 ≤ n at hi
  induction n, hi using Nat.le_induction with
  | base =>
    rw [rest,ite_eq_left rfl]
    exact B.seed_pos _
  | succ n hn ih =>
    rw [rest,ite_eq_right (by omega)]
    exact mul_pos (sub_pos.mpr (B.keeps (hy n hn (Nat.lt_succ_self _))))
      (ih fun k h₁ h₂ => hy k h₁ (by omega))

end Layers

namespace Spectrum
variable (h : Spectrum a) (hd : 0 < d) (hs : Scan d a)

lemma uses (hi : a i < a j) (hp : Passage d a i j) : 0 < h.flow hd hs i j := by
  let B := h.layers hd hs
  have h₁ : B.x (h.label i) = a i := (h.constant (h.belongs i)).symm
  have h₂ : B.x (h.label j) = a j := (h.constant (h.belongs j)).symm
  have hh : h.label i < h.label j := by
    by_contra! he
    exact hi.not_ge (h₂.symm.trans_le ((B.rise.monotone he).trans_eq h₁))
  have hy (k : ℕ) (hl : h.label i < k) (hr : k < h.label j) : B.P k (B.x k) < 0 := by
    have hx : a i < a (h.start k) := h₁.symm.trans_lt (B.rise hl)
    have hz : a (h.start k) < a j := (B.rise hr).trans_eq h₂
    have he := h.by_blocks
      (f := fun l => poly d (h.value l) (h.value k))
      (g := fun r => poly d (a r) (h.value k))
      (fun l r hs' => by rw [h.constant hs']) k
    exact he.symm.trans_lt (hp _ hx hz)
  exact div_pos (div_pos (mul_pos (B.share_pos (Nat.zero_lt_of_lt hh)) (B.residual hh hy))
    (h.multiplicity _)) (h.multiplicity _)

end Spectrum

theorem maximal (hd : 0 < d) (h : Spectrum a) (hs : Scan d a) :
    ∃ M : Data d a,
      (∀ i, HasSum (fun j => (a j-a i)^2*M.C i j) (4*a i)) ∧
      (∀ i j, a i = a j → M.C i j = 0) ∧
      ∀ i j, a i < a j → (0 < M.C i j ↔ Passage d a i j) := by
  obtain ⟨M,hM,he,hz⟩ := realize_matrix (h.upward hd hs) (h.row hd hs)
  refine ⟨M,he,hz,?_⟩
  intro i j hij
  refine ⟨M.required h.2.1,fun hp => ?_⟩
  rw [hM,Ladder.matrix,Ladder.net,Ladder.back_zero (h.upward hd hs) hij.le,sub_zero]
  exact div_pos (h.uses hd hs hij hp) (sub_pos.mpr hij)

end FlatContainers.Riesz.Reconstruction
#print axioms FlatContainers.Riesz.Reconstruction.Data.required
#print axioms FlatContainers.Riesz.Reconstruction.maximal
end


/-!
Match the two earlier matrix classes and the scalar sequence
class with their original indexing. As one application, finite
area alone suffices for exact numerical matrices of the planar
Dirichlet levels, including on unbounded open sets.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

def shift (a : ℕ → ℝ) (i : ℕ) := a (i+1)

theorem scan_two :
    Scan 2 (shift a) ↔ ∀ n : ℕ, Ladder.polynomial a n (a (n+1)) ≤ 0 := by
  have he (n : ℕ) :
      (∑ i ∈ Finset.range n, poly 2 (shift a i) (shift a n)) =
      2*Ladder.polynomial a n (a (n+1)) := by
    unfold Ladder.polynomial shift poly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  exact ⟨fun h n => by linarith only [h n,he n],fun h n => by linarith only [h n,he n]⟩

theorem planar (h : Spectrum (shift a)) :
    (∀ n : ℕ, Ladder.polynomial a n (a (n+1)) ≤ 0) ↔ Ladder.Exact a := by
  constructor
  · intro hs
    obtain ⟨M,he,_⟩ := converse (by norm_num : (0:ℝ) < 2) h (scan_two.mpr hs)
    exact ⟨⟨M.C,M.positive,M.symmetric,M.first,M.second⟩,he⟩
  rintro ⟨M,_⟩ n
  exact Ladder.polynomial_of_coordinates M
    (fun i j hi hij => by
      have hh := h.2.1 (Nat.sub_le_sub_right hij 1)
      simpa only [shift,Nat.sub_add_cancel hi,Nat.sub_add_cancel (hi.trans hij)] using hh) n

end FlatContainers.Riesz.Reconstruction

namespace FlatContainers.Riesz.Ladder.Fixed
open Reconstruction Real Set Filter Topology

theorem same_classes (a : ℕ → ℝ) :
    (Sequence a ↔ Class a) ∧ (Sequence a ↔ Class a ∧ Exact a) := by
  have hh (h : Sequence a) : Class a ∧ Exact a := by
    have hs : Reconstruction.Spectrum (shift a) := by
      refine ⟨fun i => (h.2.2.2 0).1.trans_le (h.2.1 (Nat.succ_pos _)),
        fun _ _ hij => h.2.1 (Nat.succ_le_succ hij),?_⟩
      exact tendsto_atTop_mono (fun i => h.2.1 (Nat.le_succ i)) h.2.2.1
    have he := (planar hs).mp (fun n => (h.2.2.2 n).2 n le_rfl)
    exact ⟨⟨h.1,h.2.1,h.2.2.1,⟨he.choose⟩⟩,he⟩
  exact ⟨⟨fun h => (hh h).1,of_coordinates⟩,⟨hh,fun h => of_coordinates h.1⟩⟩

end FlatContainers.Riesz.Ladder.Fixed

namespace FlatContainers.Plane.Dirichlet.Odd
open Riesz Riesz.Reconstruction Real Set Filter Topology

theorem exact_moments {U : Region} (hu : Body U) : Ladder.Exact (eigen U) := by
  have hs : Reconstruction.Spectrum (shift (eigen U)) := by
    refine ⟨fun i => Endpoint.S.positive hu (Nat.succ_pos i),
      fun _ _ hij => ordered hu (Nat.succ_le_succ hij),?_⟩
    refine tendsto_atTop.2 fun t => ?_
    obtain ⟨n,hn⟩ := finite_below compactness U hu t
    filter_upwards [eventually_ge_atTop n] with i hi
    exact hn.le.trans (ordered hu (Nat.succ_le_succ hi))
  exact (planar hs).mp fun n => (yang hu n).2 n le_rfl

end FlatContainers.Plane.Dirichlet.Odd
#print axioms FlatContainers.Riesz.Reconstruction.planar
#print axioms FlatContainers.Riesz.Ladder.Fixed.same_classes
#print axioms FlatContainers.Plane.Dirichlet.Odd.exact_moments
end

