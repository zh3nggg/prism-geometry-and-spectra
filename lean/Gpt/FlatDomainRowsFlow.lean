import Gpt.FlatDomainOddMatrix
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Intervals

/-!
Scalar Yang constraints in an arbitrary positive real dimension.
Indices start at zero. The first object describes ordered data
before grouping repeated levels, the second is a list of distinct
levels with arbitrary positive multiplicities.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

def poly (d x t : ℝ) := (t-x)*(d*t-(d+4)*x)

def Scan (d : ℝ) (a : ℕ → ℝ) :=
  ∀ n : ℕ, ∑ i ∈ Finset.range n, poly d (a i) (a n) ≤ 0

def Spectrum (a : ℕ → ℝ) := (∀ i, 0 < a i) ∧ Monotone a ∧ Tendsto a atTop atTop

structure Layers (d : ℝ) where
  x : ℕ → ℝ
  k : ℕ → ℝ
  dim : 0 < d
  pos : ∀ n, 0 < x n
  rise : StrictMono x
  large : Tendsto x atTop atTop
  count : ∀ n, 0 < k n
  scan : ∀ n, ∑ i ∈ Finset.range n, k i * poly d (x i) (x n) ≤ 0

namespace Layers
variable (B : Layers d)

def N (n : ℕ) := ∑ i ∈ Finset.range n, B.k i
def S (n : ℕ) := ∑ i ∈ Finset.range n, B.k i * B.x i
def P (n : ℕ) (t : ℝ) := ∑ i ∈ Finset.range n, B.k i * poly d (B.x i) t

lemma nextN (n : ℕ) : B.N (n+1) = B.N n+B.k n := Finset.sum_range_succ _ _
lemma nextS (n : ℕ) : B.S (n+1) = B.S n+B.k n*B.x n := Finset.sum_range_succ _ _
lemma nextP (n : ℕ) (t : ℝ) :
    B.P (n+1) t = B.P n t+B.k n*poly d (B.x n) t := Finset.sum_range_succ _ _

lemma N_nonneg (n : ℕ) : 0 ≤ B.N n := Finset.sum_nonneg fun i _ => (B.count i).le

lemma leading (hn : 0 < n) : 0 < d*B.N n := by
  apply mul_pos B.dim
  exact Finset.sum_pos (fun i _ => B.count i) ⟨0,Finset.mem_range.mpr hn⟩

lemma slope (n : ℕ) (u t : ℝ) :
    B.P n u - B.P n t = (u-t)*(d*B.N n*(u+t)-(2*d+4)*B.S n) := by
  induction n with
  | zero => simp [P,N,S]
  | succ n ih =>
    rw [B.nextP,B.nextP,B.nextN,B.nextS]
    unfold poly
    linarith only [ih]

def center (n : ℕ) := (d+2)*B.S n

lemma completed (n : ℕ) (t : ℝ) :
    d*B.N n*B.P n t = (d*B.N n*t-B.center n)^2 -
      (B.center n^2-d*B.N n*B.P n 0) := by
  unfold center
  linarith only [congrArg (fun z => d*B.N n*z) (B.slope n t 0)]

def root (n : ℕ) :=
  if n=0 then B.x 0
  else (B.center n+Real.sqrt (B.center n^2-d*B.N n*B.P n 0))/(d*B.N n)

lemma below (hn : 0 < n) (ht : B.P n t ≤ 0) : t ≤ B.root n := by
  have hh : (d*B.N n*t-B.center n)^2 ≤ B.center n^2-d*B.N n*B.P n 0 := by
    linarith only [B.completed n t,mul_nonpos_of_nonneg_of_nonpos (B.leading hn).le ht]
  rw [root,ite_eq_right hn.ne',le_div_iff₀ (B.leading hn)]
  linarith only [le_abs_self (d*B.N n*t-B.center n),Real.sqrt_sq_eq_abs (d*B.N n*t-B.center n),
    Real.sqrt_le_sqrt hh]

lemma zero (n : ℕ) : B.P n (B.root n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [P]
  have h : B.P n (B.x n) ≤ 0 := B.scan n
  have hh : 0 ≤ B.center n^2-d*B.N n*B.P n 0 := by
    linarith only [B.completed n (B.x n),mul_nonpos_of_nonneg_of_nonpos (B.leading hn).le h,
      sq_nonneg (d*B.N n*B.x n-B.center n)]
  have he : d*B.N n*B.root n-B.center n = Real.sqrt (B.center n^2-d*B.N n*B.P n 0) := by
    rw [root,ite_eq_right hn.ne',mul_div_cancel₀ _ (B.leading hn).ne']
    ring
  have hz := B.completed n (B.root n)
  rw [he,Real.sq_sqrt hh,sub_self] at hz
  exact (mul_eq_zero.mp hz).resolve_left (B.leading hn).ne'

lemma floor (n : ℕ) : B.x n ≤ B.root n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [root]
  exact B.below hn (B.scan n)

lemma height (n : ℕ) : 0 < B.root n := (B.pos n).trans_le (B.floor n)

lemma high (n : ℕ) : B.x n < B.root (n+1) :=
  (B.rise (Nat.lt_succ_self _)).trans_le (B.floor _)

lemma cap (n : ℕ) : d*B.root n ≤ (d+4)*B.x n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp only [root,ite_true]
    linarith only [B.pos 0]
  by_contra! h
  have hh : 0 < B.P n (B.root n) := by
    refine Finset.sum_pos (fun i hi => mul_pos (B.count i) ?_)
      ⟨0,Finset.mem_range.mpr hn⟩
    have hu := B.rise (Finset.mem_range.mp hi)
    exact mul_pos (sub_pos.mpr (hu.trans_le (B.floor n)))
      (sub_pos.mpr (lt_trans (mul_lt_mul_of_pos_left hu (by linarith only [B.dim])) h))
  exact hh.ne' (B.zero n)

lemma increasing (n : ℕ) : B.root n ≤ B.root (n+1) := by
  apply B.below (Nat.succ_pos _)
  rw [B.nextP,B.zero,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (B.count n).le
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (B.floor n)) (sub_nonpos.mpr (B.cap n)))

def share (n : ℕ) := (B.root (n+1)-B.root n)/(B.root (n+1)-B.x n)

lemma nonneg (n : ℕ) : 0 ≤ B.share n :=
  div_nonneg (sub_nonneg.mpr (B.increasing n)) (sub_nonneg.mpr (B.high n).le)

lemma max_share (n : ℕ) : B.share n ≤ 1 := by
  rw [share,div_le_iff₀ (sub_pos.mpr (B.high n))]
  linarith only [B.floor n]

lemma factor (n : ℕ) : B.share n*(B.root (n+1)-B.x n) = B.root (n+1)-B.root n :=
  div_mul_cancel₀ _ (sub_pos.mpr (B.high n)).ne'

def total (n : ℕ) := (2*d+4)*B.S n-d*B.N n*B.root n
def seed (n : ℕ) := d*B.k n+d*B.N n*B.share n

lemma cost (n : ℕ) :
    B.seed n*(B.root (n+1)-B.x n) +
      B.share n*(d*B.N n*B.x n-B.total n) = 4*B.k n*B.x n := by
  have hh := B.slope n (B.root (n+1)) (B.root n)
  have he := B.nextP n (B.root (n+1))
  rw [B.zero] at hh
  rw [B.zero] at he
  unfold poly at he
  apply mul_right_cancel₀ (sub_pos.mpr (B.high n)).ne'
  unfold seed total
  linarith only [hh,he,congrArg (fun z =>
    z*(d*B.N n*(B.root (n+1)+B.root n)-(2*d+4)*B.S n)) (B.factor n)]

lemma advance (n : ℕ) :
    B.total (n+1) = (1-B.share n)*B.total n+B.seed n*B.x n := by
  have hh := B.cost n
  unfold seed total at *
  rw [B.nextN,B.nextS]
  linarith only [hh,congrArg (fun z => d*B.N n*z) (B.factor n)]

end Layers
end FlatContainers.Riesz.Reconstruction
end


/-!
For each old row the unresolved part has the same target mean
at a given stage. A single share works for all rows, independently
of every preceding choice of jump lengths.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}
namespace Layers
variable (B : Layers d)

def rest (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if i=n then B.seed n else (1-B.share n)*rest i n

def send (i j : ℕ) := B.share j*B.rest i j

lemma seed_pos (n : ℕ) : 0 < B.seed n := by
  unfold seed
  exact add_pos_of_pos_of_nonneg (mul_pos B.dim (B.count n))
    (mul_nonneg (mul_nonneg B.dim.le (B.N_nonneg n)) (B.nonneg n))

lemma rest_nonneg (i n : ℕ) : 0 ≤ B.rest i n := by
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    rw [rest]
    split_ifs
    · exact (B.seed_pos _).le
    exact mul_nonneg (sub_nonneg.mpr (B.max_share _)) ih

lemma fresh (hi : n ≤ i) : B.rest i n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rest,ite_eq_right (by omega),ih (by omega),mul_zero]

lemma send_nonneg (i j : ℕ) : 0 ≤ B.send i j :=
  mul_nonneg (B.nonneg _) (B.rest_nonneg _ _)

lemma early (hi : j ≤ i) : B.send i j = 0 := by
  rw [send,B.fresh hi,mul_zero]

lemma sums (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n+1), B.rest i (n+1)*f i) =
      (1-B.share n)*(∑ i ∈ Finset.range n, B.rest i n*f i)+B.seed n*f n := by
  rw [Finset.sum_range_succ,rest,ite_eq_left rfl,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [rest,ite_eq_right (Finset.mem_range.mp hi).ne,mul_assoc]

lemma mass (n : ℕ) : (∑ i ∈ Finset.range n, B.rest i n) = d*B.N n := by
  induction n with
  | zero => simp [N]
  | succ n ih =>
    have hh := B.sums n (fun _ => 1)
    simp only [mul_one,ih] at hh
    rw [hh,B.nextN,seed]
    ring

lemma mean (n : ℕ) : (∑ i ∈ Finset.range n, B.rest i n*B.x i) = B.total n := by
  induction n with
  | zero => simp [total,N,S]
  | succ n ih =>
    rw [B.sums,ih,B.advance]

lemma rest_step (hi : i < n) :
    B.rest i (n+1) = B.rest i n-B.send i n ∧
    B.rest i (n+1)*B.root (n+1) = B.rest i n*B.root n-B.send i n*B.x n := by
  rw [rest,ite_eq_right hi.ne,send]
  constructor
  · ring
  linarith only [congrArg (fun z => B.rest i n*z) (B.factor n)]

def pending (i n : ℕ) := B.rest i n*B.root n

lemma pending_nonneg (i n : ℕ) : 0 ≤ B.pending i n :=
  mul_nonneg (B.rest_nonneg i n) (B.height n).le

lemma later (hi : i < n) (hm : n ≤ m) :
    B.pending i m+(B.rest i n-B.rest i m)*B.x n ≤ B.pending i n ∧
      B.rest i m ≤ B.rest i n := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h := B.rest_step (hi.trans_le hm)
    have hh := mul_le_mul_of_nonneg_left (B.rise.monotone hm) (B.send_nonneg i m)
    constructor
    · unfold pending at *
      linarith only [ih.1,h.2,hh,congrArg (fun y => y*B.x n) h.1]
    linarith only [ih.2,h.1,B.send_nonneg i m]

lemma drop (hi : i < n) (hm : n ≤ m) : B.pending i m ≤ B.pending i n := by
  obtain ⟨h₁,h₂⟩ := B.later hi hm
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₂) (B.pos n).le)) h₁

lemma small (i : ℕ) : Tendsto (B.rest i) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall (fun n =>
    hx.trans_le (B.rest_nonneg i n)),?_⟩
  intro ε he
  filter_upwards [eventually_ge_atTop (i+1),
    B.large.eventually (eventually_gt_atTop (B.pending i (i+1)/ε))] with n hn h
  have hh := (div_lt_iff₀ he).mp h
  have ht := B.drop (Nat.lt_succ_self i) hn
  unfold pending at *
  apply lt_of_mul_lt_mul_right _ (B.height n).le
  linarith only [hh,ht,mul_le_mul_of_nonneg_right (B.floor n) he.le]

lemma vanishes (i : ℕ) : Tendsto (B.pending i) atTop (𝓝 0) := by
  let V := {y : ℝ | ∃ n : ℕ, i < n ∧ y = B.pending i n}
  have hw : BddBelow V := by
    refine ⟨0,?_⟩
    rintro y ⟨n,_,rfl⟩
    exact B.pending_nonneg _ _
  have hv : V.Nonempty := ⟨_,i+1,Nat.lt_succ_self _,rfl⟩
  have hl : Tendsto (B.pending i) atTop (𝓝 (sInf V)) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro t ht
      filter_upwards [eventually_gt_atTop i] with n hn
      exact ht.trans_le (csInf_le hw ⟨n,hn,rfl⟩)
    intro t ht
    obtain ⟨y,⟨n,hn,rfl⟩,hy⟩ := exists_lt_of_csInf_lt hv ht
    filter_upwards [eventually_ge_atTop n] with m hm using (B.drop hn hm).trans_lt hy
  have h (n : ℕ) (hn : i < n) :
      sInf V + B.rest i n*B.x n ≤ B.pending i n := by
    have hh := hl.add (((tendsto_const_nhds (x := B.rest i n)).sub (B.small i)).mul_const (B.x n))
    rw [sub_zero] at hh
    apply le_of_tendsto hh
    filter_upwards [eventually_ge_atTop n] with m hm using (B.later hn hm).1
  have he : sInf V = 0 := by
    have hh : d*sInf V ≤ (d+4)*(sInf V-sInf V) := by
      apply le_of_tendsto_of_tendsto (hl.const_mul d)
        ((hl.sub (tendsto_const_nhds (x := sInf V))).const_mul (d+4))
      filter_upwards [eventually_gt_atTop i] with n hn
      have h₀ := mul_le_mul_of_nonneg_left (h n hn) (show 0 ≤ d+4 by linarith only [B.dim])
      have h₁ := mul_le_mul_of_nonneg_left (B.cap n) (B.rest_nonneg i n)
      unfold pending at *
      linarith only [h₀,h₁]
    have hn : 0 ≤ sInf V := ge_of_tendsto' hl (B.pending_nonneg i)
    rcases hn.eq_or_lt with he|he
    · exact he.symm
    linarith only [hh,mul_pos B.dim he]
  rwa [he] at hl

end Layers
end FlatContainers.Riesz.Reconstruction
end


/-!
The four nonnegative row sums converge individually. Their
differences give both required equalities, and grouping can be
undone without rearranging conditionally convergent series.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}
namespace Layers
variable (B : Layers d)

lemma segment (hi : i < n) :
    (∑ j ∈ Finset.range n, B.send i j) = B.seed i-B.rest i n ∧
    (∑ j ∈ Finset.range n, B.send i j*B.x j) =
      B.seed i*B.root (i+1)-B.pending i n := by
  change i+1 ≤ n at hi
  induction n, hi using Nat.le_induction with
  | base =>
    have he (j : ℕ) (hj : j ∈ Finset.range (i+1)) : B.send i j = 0 :=
      B.early (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have he' (j : ℕ) (hj : j ∈ Finset.range (i+1)) : B.send i j*B.x j = 0 := by
      rw [he j hj,zero_mul]
    rw [Finset.sum_eq_zero he,Finset.sum_eq_zero he',
      pending,rest,ite_eq_left rfl,sub_self,sub_self]
    exact ⟨rfl,rfl⟩
  | succ n hn ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih.1,ih.2]
    obtain ⟨h₁,h₂⟩ := B.rest_step (show i < n from hn)
    unfold pending
    constructor <;> linarith only [h₁,h₂]

theorem outgoing (i : ℕ) :
    HasSum (B.send i) (B.seed i) ∧
    HasSum (fun j => B.send i j*B.x j) (B.seed i*B.root (i+1)) := by
  constructor
  · rw [hasSum_iff_tendsto_nat_of_nonneg (B.send_nonneg i)]
    have ht := (B.small i).const_sub (B.seed i)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop i] with n hn using (B.segment hn).1.symm
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg (B.send_nonneg i j) (B.pos j).le)]
    have ht := (B.vanishes i).const_sub (B.seed i*B.root (i+1))
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop i] with n hn using (B.segment hn).2.symm

theorem incoming (i : ℕ) :
    HasSum (fun j => B.send j i) (B.share i*(d*B.N i)) ∧
    HasSum (fun j => B.send j i*B.x j) (B.share i*B.total i) := by
  have he (j : ℕ) (hj : j ∉ Finset.range i) : B.send j i = 0 :=
    B.early (not_lt.mp (by simpa using hj))
  constructor
  · rw [← B.mass,Finset.mul_sum]
    exact hasSum_sum_of_ne_finset_zero he
  rw [← B.mean,Finset.mul_sum]
  simp only [← mul_assoc]
  exact hasSum_sum_of_ne_finset_zero (fun j hj => by rw [he j hj,zero_mul])

lemma both (i : ℕ) :
    B.seed i-B.share i*(d*B.N i) = d*B.k i ∧
    B.seed i*B.root (i+1)-B.share i*B.total i-d*B.k i*B.x i = 4*B.k i*B.x i := by
  have h := B.cost i
  unfold seed at *
  constructor <;> linarith only [h]

end Layers
end FlatContainers.Riesz.Reconstruction
#print axioms FlatContainers.Riesz.Reconstruction.Layers.outgoing
#print axioms FlatContainers.Riesz.Reconstruction.Layers.incoming
end


/-!
Repeated levels are collected into finite consecutive blocks.
The inverse construction divides each block total by its number
of entries. The resulting infinite sums are checked by prefixes.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}
namespace Spectrum
variable (h : Spectrum a)

include h in
lemma exists_after (n : ℕ) : ∃ j, a n < a j :=
  (h.2.2.eventually (eventually_gt_atTop _)).exists

def after (n : ℕ) := Nat.find (h.exists_after n)
def start : ℕ → ℕ
  | 0 => 0
  | n+1 => h.after (start n)

def value (n : ℕ) := a (h.start n)
def count (n : ℕ) : ℝ := ↑(h.start (n+1)-h.start n)
def block (n : ℕ) := Finset.Ico (h.start n) (h.start (n+1))

lemma climb (n : ℕ) : h.value n < h.value (n+1) :=
  Nat.find_spec (h.exists_after (h.start n))

lemma increases : StrictMono h.start := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_of_not_ge (fun he => (h.climb n).not_ge (h.2.1 he))

lemma room (n : ℕ) : n ≤ h.start n := h.increases.id_le n

lemma multiplicity (n : ℕ) : 0 < h.count n := by
  unfold count
  exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt (h.increases (Nat.lt_succ_self _)))

lemma constant (hj : j ∈ h.block i) : a j = h.value i := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
  exact le_antisymm (not_lt.mp (Nat.find_min (h.exists_after (h.start i)) hu)) (h.2.1 hl)

lemma exists_block (j : ℕ) : ∃ i, j < h.start (i+1) :=
  ⟨j,(Nat.lt_succ_self _).trans_le (h.room _)⟩

def label (j : ℕ) := Nat.find (h.exists_block j)

lemma belongs (j : ℕ) : j ∈ h.block (h.label j) := by
  refine Finset.mem_Ico.mpr ⟨?_,Nat.find_spec (h.exists_block j)⟩
  rcases Nat.eq_zero_or_pos (h.label j) with he|he
  · rw [he,start]
    exact Nat.zero_le _
  have hh : ¬ j < h.start (h.label j-1+1) :=
    Nat.find_min (h.exists_block j) (show h.label j-1 < h.label j by omega)
  rw [Nat.sub_add_cancel he] at hh
  exact le_of_not_gt hh

lemma same (hj : j ∈ h.block i) : h.label j = i := by
  have he : a j = h.value (h.label j) := h.constant (h.belongs j)
  exact (strictMono_nat_of_lt_succ h.climb).injective (he.symm.trans (h.constant hj))

lemma by_blocks {f g : ℕ → ℝ} (he : ∀ i j, j ∈ h.block i → g j = f i) (n : ℕ) :
    (∑ j ∈ Finset.range (h.start n), g j) = ∑ i ∈ Finset.range n, h.count i*f i := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have hh := Finset.sum_range_add_sum_Ico g (h.increases (Nat.lt_succ_self n)).le
    rw [← hh,ih,Finset.sum_range_succ _ n]
    congr 1
    unfold block at he
    rw [Finset.sum_congr rfl (g := fun _ => f n) (he n),Finset.sum_const,
      Nat.card_Ico,nsmul_eq_mul,count]

def layers (hd : 0 < d) (hs : Scan d a) : Layers d where
  x := h.value
  k := h.count
  dim := hd
  pos := fun i => h.1 _
  rise := strictMono_nat_of_lt_succ h.climb
  large := h.2.2.comp h.increases.tendsto_atTop
  count := h.multiplicity
  scan := by
    intro n
    have hh := h.by_blocks
      (f := fun i => poly d (h.value i) (h.value n))
      (g := fun j => poly d (a j) (h.value n))
      (fun i j hj => by rw [h.constant hj]) n
    rw [← hh]
    exact hs (h.start n)

lemma split_sum {f : ℕ → ℝ} (hf : HasSum f t) (hp : ∀ i, 0 ≤ f i) :
    HasSum (fun j => f (h.label j)/h.count (h.label j)) t := by
  let g (j : ℕ) := f (h.label j)/h.count (h.label j)
  have hg (j : ℕ) : 0 ≤ g j := div_nonneg (hp _) (h.multiplicity _).le
  have he (n : ℕ) :
      (∑ j ∈ Finset.range (h.start n), g j) = ∑ i ∈ Finset.range n, f i := by
    have hh := h.by_blocks (f := fun i => f i/h.count i) (g := g)
      (fun i j hj => by unfold g; rw [h.same hj]) n
    rw [hh]
    exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (h.multiplicity _).ne'
  have hm : Monotone (fun k => ∑ j ∈ Finset.range k, g j) := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun k _ _ => hg k)
  apply (hasSum_iff_tendsto_nat_of_nonneg hg t).2
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro y hy
    obtain ⟨n,hn⟩ := (hf.tendsto_sum_nat.eventually (lt_mem_nhds hy)).exists
    change y < ∑ i ∈ Finset.range n, f i at hn
    rw [← he n] at hn
    filter_upwards [eventually_ge_atTop (h.start n)] with k hk using lt_of_lt_of_le hn (hm hk)
  intro y hy
  filter_upwards [hf.tendsto_sum_nat.eventually (gt_mem_nhds hy)] with n hn
  change (∑ i ∈ Finset.range n, f i) < y at hn
  rw [← he n] at hn
  exact lt_of_le_of_lt (hm (h.room n)) hn

end Spectrum
end FlatContainers.Riesz.Reconstruction
end

