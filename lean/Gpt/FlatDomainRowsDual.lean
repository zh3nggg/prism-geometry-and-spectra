import Gpt.FlatDomainRowsExtend

/-!
The scalar scan is complete for finite pairwise multiplier
tests. The pair constraint is the discrete divided-difference
condition from the Harrell–Stubbe method. Test coefficients may
depend on the label, even within a repeated level.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

structure Test (a f g : ℕ → ℝ) (n : ℕ) : Prop where
  stop : ∀ j, n ≤ j → f j = 0 ∧ g j = 0
  pair : ∀ i j, a i < a j → f i-f j ≤ (a j-a i)*(g i+g j)

def Dual (d : ℝ) (a : ℕ → ℝ) :=
  ∀ n f g, Test a f g n → ∑ i ∈ Finset.range n, (d*f i-4*a i*g i) ≤ 0

def StrictDual (d : ℝ) (a : ℕ → ℝ) :=
  ∀ n f g, Test a f g n → (∃ i < n, f i ≠ 0 ∨ g i ≠ 0) →
    ∑ i ∈ Finset.range n, (d*f i-4*a i*g i) < 0

def StrictScan (d : ℝ) (a : ℕ → ℝ) :=
  ∀ n : ℕ, a 0 < a n → ∑ i ∈ Finset.range n, poly d (a i) (a n) < 0

namespace Data
variable (M : Data d a) {f g : ℕ → ℝ}

def charge (f g : ℕ → ℝ) (i j : ℕ) :=
  (a j-a i)*M.C i j*f i-(a j-a i)^2*M.C i j*g i

lemma left (ht : Test a f g n) (h : a i ≤ a j) :
    M.charge f g i j+M.charge f g j i ≤ 0 := by
  unfold charge
  rw [M.symmetric j i]
  rcases h.eq_or_lt with he|he
  · rw [he]
    simp
  have hh := mul_le_mul_of_nonneg_left (ht.pair i j he)
    (mul_nonneg (sub_nonneg.mpr h) (M.positive i j))
  linarith only [hh]

lemma pair_charge (ht : Test a f g n) (i j : ℕ) :
    M.charge f g i j+M.charge f g j i ≤ 0 := by
  rcases le_total (a i) (a j) with hh|hh
  · exact M.left ht hh
  rw [add_comm]
  exact M.left ht hh

lemma inside (ht : Test a f g n) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, M.charge f g i j) ≤ 0 := by
  have hh : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (M.charge f g i j+M.charge f g j i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => M.pair_charge ht i j
  simp only [Finset.sum_add_distrib] at hh
  conv at hh => lhs; rhs; rw [Finset.sum_comm]
  linarith only [hh]

lemma truncation (ht : Test a f g n) (i : ℕ) :
    (∀ j, M.charge f g i j ≤ if j < n then M.charge f g i j else 0) ∧
    HasSum (fun j => if j < n then M.charge f g i j else 0)
      (∑ j ∈ Finset.range n, M.charge f g i j) := by
  constructor
  · intro j
    split_ifs with hj
    · exact le_rfl
    obtain ⟨he,hg⟩ := ht.stop j (not_lt.mp hj)
    have hh := M.pair_charge ht i j
    simpa only [charge,he,hg,mul_zero,sub_zero,add_zero] using hh
  have hh : HasSum (fun j => if j < n then M.charge f g i j else 0)
      (∑ j ∈ Finset.range n, if j < n then M.charge f g i j else 0) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => ite_eq_right (by simpa using hj))
  have he : (∑ j ∈ Finset.range n, if j < n then M.charge f g i j else 0) =
      ∑ j ∈ Finset.range n, M.charge f g i j :=
    Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
  rwa [he] at hh

variable (he : ∀ i, HasSum (fun j => (a j-a i)^2*M.C i j) (4*a i))

include he in
lemma total (f g : ℕ → ℝ) (i : ℕ) : HasSum (M.charge f g i) (d*f i-4*a i*g i) :=
  ((M.first i).mul_right (f i)).sub ((he i).mul_right (g i))

include he in
lemma test_row (ht : Test a f g n) (i : ℕ) :
    d*f i-4*a i*g i ≤ ∑ j ∈ Finset.range n, M.charge f g i j := by
  obtain ⟨h₁,h₂⟩ := M.truncation ht i
  exact hasSum_le h₁ (M.total he f g i) h₂

include he in
theorem test : Dual d a := by
  intro n f g ht
  exact (Finset.sum_le_sum (fun i _ => M.test_row he ht i)).trans (M.inside ht)

include he in
lemma strict_test_row (ht : Test a f g n) (hj : n ≤ j)
    (ha : a i < a j) (hp : 0 < M.C i j) (hh : f i < (a j-a i)*g i) :
    d*f i-4*a i*g i < ∑ k ∈ Finset.range n, M.charge f g i k := by
  obtain ⟨h₁,h₂⟩ := M.truncation ht i
  have hl : M.charge f g i j < (if j < n then M.charge f g i j else 0) := by
    rw [ite_eq_right (not_lt.mpr hj),charge]
    linarith only [mul_lt_mul_of_pos_left hh (mul_pos (sub_pos.mpr ha) hp)]
  exact hasSum_lt h₁ hl (M.total he f g i) h₂

end Data
end FlatContainers.Riesz.Reconstruction
end


/-!
Sharpness of the multiplier tests. Every positive-width index
cut is strict precisely when every nonzero finite test is strict.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

namespace Test
variable {f g : ℕ → ℝ}

lemma witness (ht : Test a f g n) (h : Spectrum a) (hi : f i ≠ 0 ∨ g i ≠ 0) :
    ∃ j, n ≤ j ∧ a i < a j ∧ f i < (a j-a i)*g i := by
  obtain ⟨j,hj,hij⟩ :=
    ((eventually_ge_atTop n).and (h.2.2.eventually (eventually_gt_atTop (a i)))).exists
  obtain ⟨k,hk,hjk⟩ :=
    ((eventually_ge_atTop n).and (h.2.2.eventually (eventually_gt_atTop (a j)))).exists
  have hik := lt_trans hij hjk
  obtain ⟨hf,hg⟩ := ht.stop j hj
  obtain ⟨hf',hg'⟩ := ht.stop k hk
  have h₁ := ht.pair i j hij
  have h₂ := ht.pair i k hik
  rw [hf,hg,sub_zero,add_zero] at h₁
  rw [hf',hg',sub_zero,add_zero] at h₂
  rcases h₁.eq_or_lt with he|he
  · rcases h₂.eq_or_lt with he'|he'
    · have h₀ : (a k-a j)*g i = 0 := by linarith only [he,he']
      have hgi := (mul_eq_zero.mp h₀).resolve_left (sub_pos.mpr hjk).ne'
      rw [hgi,mul_zero] at he
      exact False.elim (hi.elim (fun h => h he) (fun h => h hgi))
    exact ⟨k,hk,hik,he'⟩
  exact ⟨j,hj,hij,he⟩

def hinge (a : ℕ → ℝ) (n i : ℕ) := max (a n-a i) 0

lemma special (h : Monotone a) (n : ℕ) :
    Test a (fun i => hinge a n i ^ 2) (hinge a n) n := by
  constructor
  · intro j hj
    simp [hinge,max_eq_right (sub_nonpos.mpr (h hj))]
  intro i j hij
  unfold hinge
  rcases le_or_gt (a n) (a i) with h₀|h₀
  · rw [max_eq_right (sub_nonpos.mpr h₀),max_eq_right (sub_nonpos.mpr (h₀.trans hij.le))]
    norm_num
  rw [max_eq_left (sub_nonneg.mpr h₀.le)]
  rcases le_or_gt (a j) (a n) with hj|hj
  · rw [max_eq_left (sub_nonneg.mpr hj)]
    exact le_of_eq (by ring)
  rw [max_eq_right (sub_nonpos.mpr hj.le)]
  linarith only [mul_nonneg (sub_nonneg.mpr h₀.le) (sub_nonneg.mpr hj.le)]

lemma value (h : Monotone a) (d : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, poly d (a i) (a n)) =
      ∑ i ∈ Finset.range n, (d*(hinge a n i)^2-4*a i*hinge a n i) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold poly hinge
  rw [max_eq_left (sub_nonneg.mpr (h (Finset.mem_range.mp hi).le))]
  ring

end Test

theorem dual_iff (hd : 0 < d) (h : Spectrum a) : Scan d a ↔ Dual d a := by
  constructor
  · intro hs
    obtain ⟨M,he,_⟩ := converse hd h hs
    exact M.test he
  intro hh n
  rw [Test.value h.2.1]
  exact hh n _ _ (Test.special h.2.1 n)

theorem strict_scan (h : Spectrum a) (hs : StrictScan d a) : Scan d a := by
  intro n
  rcases (h.2.1 (Nat.zero_le n)).eq_or_lt with he|he
  · apply Finset.sum_nonpos
    intro i hi
    have hh : a i = a n := le_antisymm (h.2.1 (Finset.mem_range.mp hi).le)
      (he.symm.trans_le (h.2.1 (Nat.zero_le _)))
    rw [poly,hh,sub_self,zero_mul]
  exact (hs n he).le

theorem strict_iff (hd : 0 < d) (h : Spectrum a) : StrictScan d a ↔ StrictDual d a := by
  constructor
  · intro hs
    obtain ⟨M,he,_,hm⟩ := maximal hd h (strict_scan h hs)
    intro n f g ht hr
    obtain ⟨i,hi,hi'⟩ := hr
    obtain ⟨j,hj,hij,hf⟩ := ht.witness h hi'
    have hp : 0 < M.C i j := (hm i j hij).mpr
      (fun k hki _ => hs k ((h.2.1 (Nat.zero_le i)).trans_lt hki))
    exact (Finset.sum_lt_sum (fun k _ => M.test_row he ht k)
      ⟨i,Finset.mem_range.mpr hi,M.strict_test_row he ht hj hij hp hf⟩).trans_le (M.inside ht)
  intro hh n hn
  rw [Test.value h.2.1]
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun he => by simp [he] at hn)
  have he : 0 < Test.hinge a n 0 := (sub_pos.mpr hn).trans_le (le_max_left _ _)
  exact hh n _ _ (Test.special h.2.1 n) ⟨0,hn',Or.inr he.ne'⟩

end FlatContainers.Riesz.Reconstruction
#print axioms FlatContainers.Riesz.Reconstruction.dual_iff
#print axioms FlatContainers.Riesz.Reconstruction.strict_iff
end

