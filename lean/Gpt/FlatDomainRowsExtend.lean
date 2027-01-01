import Gpt.FlatDomainRowsMax

/-!
Finite lists admit unbounded continuations. Following the prescribed
prefix, repeat its final level enough times. Each later block
increases the height by a fixed factor and the cumulative number of
entries by a fixed integer factor.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

structure Prefix (d : ℝ) (a : ℕ → ℝ) (m : ℕ) : Prop where
  pos : 0 < a 0
  mono : ∀ i j, i ≤ j → j ≤ m → a i ≤ a j
  scan : ∀ n, n ≤ m → ∑ i ∈ Finset.range n, poly d (a i) (a n) ≤ 0

structure Scale (d : ℝ) where
  q : ℝ
  r : ℕ
  dim : 0 < d
  growth : 1 < q
  rate : d*q-(d+4) = -2
  count : 0 < r
  size : d*q^2 ≤ 2*r*(q-1)

namespace Scale

theorem exists_scale (hd : 0 < d) : Nonempty (Scale d) := by
  let q := 1+2/d
  have hq : 1 < q := by unfold q; linarith only [div_pos (by norm_num : (0:ℝ)<2) hd]
  have hp := sub_pos.mpr hq
  obtain ⟨r,hr⟩ := exists_nat_gt (d*q^2/(2*(q-1)))
  have ht := (div_lt_iff₀ (by positivity)).mp hr
  have h₀ : 0 < (r:ℝ) := lt_trans (div_pos (mul_pos hd (sq_pos_of_pos (by linarith))) (by positivity)) hr
  refine ⟨⟨q,r,hd,hq,?_,by exact_mod_cast h₀,by linarith only [ht]⟩⟩
  unfold q
  rw [mul_add,mul_div_cancel₀ _ hd.ne']
  ring

variable (B : Scale d)

def stop (m : ℕ) : ℕ → ℕ
  | 0 => m+1
  | n+1 => stop m n + stop m n * B.r

lemma positive (m n : ℕ) : 0 < B.stop m n := by
  induction n with
  | zero => exact Nat.succ_pos _
  | succ n ih =>
    rw [stop]
    exact lt_of_lt_of_le ih (Nat.le_add_right _ _)

lemma grows (m : ℕ) : StrictMono (B.stop m) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [stop]
  exact lt_add_of_pos_right _ (Nat.mul_pos (B.positive _ _) B.count)

lemma past (m n : ℕ) : m < B.stop m n :=
  show B.stop m 0 ≤ B.stop m n from (B.grows m).monotone (Nat.zero_le _)

lemma beyond (m j : ℕ) : ∃ n, j < B.stop m (n+1) :=
  ⟨j,(Nat.lt_succ_self _).trans_le ((B.grows m).id_le _)⟩

def stage (m j : ℕ) := Nat.find (B.beyond m j)

lemma begin_at (hj : m < j) : B.stop m (B.stage m j) ≤ j := by
  rcases Nat.eq_zero_or_pos (B.stage m j) with he|he
  · rw [he,stop]
    exact hj
  have hh : ¬ j < B.stop m (B.stage m j-1+1) :=
    Nat.find_min (B.beyond m j) (show B.stage m j-1 < B.stage m j by omega)
  rw [Nat.sub_add_cancel he] at hh
  exact le_of_not_gt hh

lemma inside (m j : ℕ) : j < B.stop m (B.stage m j+1) :=
  Nat.find_spec (B.beyond m j)

lemma stage_mono (m : ℕ) : Monotone (B.stage m) := by
  intro i j hij
  exact Nat.find_min' (B.beyond m i) (hij.trans_lt (B.inside m j))

lemma label (hl : B.stop m n ≤ j) (hr : j < B.stop m (n+1)) :
    B.stage m j = n := by
  apply le_antisymm (Nat.find_min' (B.beyond m j) hr)
  by_contra! h
  exact (B.inside m j).not_ge (((B.grows m).monotone h).trans hl)

def extend (a : ℕ → ℝ) (m j : ℕ) :=
  if j ≤ m then a j else B.q^(B.stage m j)*a m

lemma agrees (a : ℕ → ℝ) (hj : j ≤ m) : B.extend a m j = a j := ite_eq_left hj

lemma layer (a : ℕ → ℝ) (hl : B.stop m n ≤ j) (hr : j < B.stop m (n+1)) :
    B.extend a m j = B.q^n*a m := by
  rw [extend,ite_eq_right (not_le.mpr ((B.past m n).trans_le hl)),B.label hl hr]

lemma start (a : ℕ → ℝ) (m n : ℕ) : B.extend a m (B.stop m n) = B.q^n*a m :=
  B.layer a le_rfl (B.grows m (Nat.lt_succ_self n))

lemma ordered (h : Prefix d a m) : Monotone (B.extend a m) := by
  have hp := h.pos.trans_le (h.mono 0 m (Nat.zero_le _) le_rfl)
  intro i j hij
  rcases le_or_gt j m with hj|hj
  · rw [B.agrees a (hij.trans hj),B.agrees a hj]
    exact h.mono _ _ hij hj
  simp only [extend,ite_eq_right (not_le.mpr hj)]
  split_ifs with hi
  · exact (h.mono _ _ hi le_rfl).trans (le_mul_of_one_le_left hp.le (one_le_pow₀ B.growth.le))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ B.growth.le (B.stage_mono m hij)) hp.le

lemma spectrum (h : Prefix d a m) : Spectrum (B.extend a m) := by
  have hm := B.ordered h
  have hp := h.pos.trans_le (h.mono 0 m (Nat.zero_le _) le_rfl)
  refine ⟨fun i => ?_,hm,?_⟩
  · exact h.pos.trans_le ((B.agrees a (Nat.zero_le m)).symm.trans_le (hm (Nat.zero_le i)))
  refine tendsto_atTop_atTop_of_monotone hm ?_
  intro t
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt B.growth).atTop_mul_const hp
    |>.eventually (eventually_ge_atTop t)).exists
  exact ⟨B.stop m n,le_trans hn (B.start a m n).ge⟩

end Scale
end FlatContainers.Riesz.Reconstruction
end

noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

def sum (d : ℝ) (a : ℕ → ℝ) (n : ℕ) (u : ℝ) :=
  ∑ i ∈ Finset.range n, poly d (a i) u

lemma agrees {b : ℕ → ℝ} (he : ∀ i, i ≤ n → b i = a i) :
    sum d b n (b n) = sum d a n (a n) := by
  rw [he n le_rfl]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [he i (Finset.mem_range.mp hi).le]

lemma upper (hd : 0 < d) (ha : 0 ≤ t) (hu : t ≤ u) : poly d t u ≤ d*u^2 := by
  unfold poly
  have hh := mul_nonneg (sub_nonneg.mpr hu)
    (mul_nonneg (show 0 ≤ d+4 by linarith) ha)
  have he := mul_nonneg (mul_nonneg hd.le ha) (ha.trans hu)
  linarith only [hh,he]

lemma repeat_block (a : ℕ → ℝ) (hm : m ≤ n) (he : ∀ j, m ≤ j → j < n → a j=t) :
    sum d a n u = sum d a m u + ↑(n-m)*(poly d t u) := by
  unfold sum
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  have hh : (∑ j ∈ Finset.Ico m n, poly d (a j) u) =
      ∑ _ ∈ Finset.Ico m n, poly d t u := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2]
  rw [hh,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]

namespace Scale
variable (B : Scale d)

lemma old_cost (h : Prefix d a m) (n : ℕ) :
    sum d (B.extend a m) (B.stop m n) (B.q^(n+1)*a m) ≤
      B.stop m n * (d*B.q^2) * (B.q^n*a m)^2 := by
  have hh : sum d (B.extend a m) (B.stop m n) (B.q^(n+1)*a m) ≤
      ∑ _ ∈ Finset.range (B.stop m n), d*(B.q^(n+1)*a m)^2 := by
    refine Finset.sum_le_sum (fun i hi => upper B.dim ((B.spectrum h).1 i).le ?_)
    apply (B.ordered h (Finset.mem_range.mp hi).le).trans
    rw [B.start]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ B.growth.le (Nat.le_succ n))
      ((h.pos.trans_le (h.mono 0 m (Nat.zero_le _) le_rfl)).le)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ] at hh
  rw [pow_succ]
  exact hh.trans_eq (by ring)

lemma block_cost (n : ℕ) (x : ℝ) :
    poly d (B.q^n*x) (B.q^(n+1)*x) = -2*(B.q-1)*(B.q^n*x)^2 := by
  unfold poly
  rw [pow_succ,show d*(B.q^n*B.q*x)-(d+4)*(B.q^n*x) =
    (d*B.q-(d+4))*(B.q^n*x) by ring,B.rate]
  ring

lemma next_cost (h : Prefix d a m) (n : ℕ) :
    sum d (B.extend a m) (B.stop m (n+1)) (B.q^(n+1)*a m) ≤ 0 := by
  rw [repeat_block _ (B.grows m (Nat.lt_succ_self n)).le (fun j hj hj' => B.layer a hj hj'),B.block_cost]
  have he : B.stop m (n+1)-B.stop m n = B.stop m n*B.r := by
    rw [stop,Nat.add_sub_cancel_left]
  rw [he,Nat.cast_mul]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left B.size (Nat.cast_nonneg (α := ℝ) (B.stop m n)))
    (sq_nonneg (B.q^n*a m))
  linarith only [B.old_cost h n,hh]

lemma all_cost (h : Prefix d a m) (n : ℕ) :
    sum d (B.extend a m) (B.stop m n) (B.q^n*a m) ≤ 0 := by
  cases n with
  | succ n => exact B.next_cost h n
  | zero =>
    rw [stop,pow_zero,one_mul]
    have he : sum d (B.extend a m) m (a m) ≤ 0 := by
      have hh := Reconstruction.agrees (d := d) (a := a) (n := m) (fun _ hi => B.agrees a hi)
      rw [B.agrees a le_rfl] at hh
      exact hh.trans_le (h.scan m le_rfl)
    unfold sum at *
    rw [Finset.sum_range_succ,B.agrees a le_rfl,poly,sub_self,zero_mul,add_zero]
    exact he

theorem admissible (h : Prefix d a m) : Scan d (B.extend a m) := by
  intro j
  change sum d (B.extend a m) j (B.extend a m j) ≤ 0
  rcases le_or_gt j m with hj|hj
  · rw [Reconstruction.agrees (a := a) (fun i hi => B.agrees a (hi.trans hj))]
    exact h.scan j hj
  let n := B.stage m j
  have hl : B.stop m n ≤ j := B.begin_at hj
  have hr : j < B.stop m (n+1) := B.inside _ _
  rw [B.layer a hl hr,repeat_block _ hl
    (fun i hi hi' => B.layer a hi (hi'.trans hr))]
  simp only [poly,sub_self,zero_mul,mul_zero,add_zero]
  exact B.all_cost h n

end Scale
end FlatContainers.Riesz.Reconstruction
end

noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

def Extends (a b : ℕ → ℝ) (m : ℕ) :=
  Spectrum b ∧ ∀ i, i ≤ m → b i = a i

theorem finite_exact (hd : 0 < d) :
    Prefix d a m ↔ ∃ b, Extends a b m ∧ Full d b := by
  constructor
  · intro h
    obtain ⟨B⟩ := Scale.exists_scale hd
    exact ⟨B.extend a m,⟨B.spectrum h,fun _ hi => B.agrees a hi⟩,
      converse hd (B.spectrum h) (B.admissible h)⟩
  rintro ⟨b,⟨hb,he⟩,hf⟩
  have hh := (equivalence hd hb).2.mpr hf
  refine ⟨(hb.1 0).trans_eq (he 0 (Nat.zero_le _)),?_,?_⟩
  · intro i j hij hj
    rw [← he i (hij.trans hj),← he j hj]
    exact hb.2.1 hij
  intro n hn
  exact (agrees (d := d) (fun _ hi => he _ (hi.trans hn))).symm.trans_le (hh n)

theorem finite_weak (hd : 0 < d) :
    Prefix d a m ↔ ∃ b, Extends a b m ∧ Nonempty (Data d b) := by
  rw [finite_exact hd]
  refine exists_congr fun b => ?_
  exact and_congr_right (fun he => (equivalence hd he.1).2.symm.trans (equivalence hd he.1).1)

end FlatContainers.Riesz.Reconstruction
#print axioms FlatContainers.Riesz.Reconstruction.Scale.admissible
#print axioms FlatContainers.Riesz.Reconstruction.finite_exact
#print axioms FlatContainers.Riesz.Reconstruction.finite_weak
end

