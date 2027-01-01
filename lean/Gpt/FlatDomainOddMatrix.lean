import Gpt.FlatDomainOddRoot

/-!
Symmetric nonnegative coordinate weights can be constructed from
signed edge masses by dividing their net value by the level jump.
A point or a block of equal levels has an explicit finite moment.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n i j m : ℕ} {x z t : ℝ}

def Moment (w : ℕ → ℝ) (i : ℕ) (f : ℕ → ℝ) (u v : ℝ) :=
  HasSum f u ∧ HasSum (fun j => (w j-w i)*f j) v

def block (s : Finset ℕ) (p : ℝ) (j : ℕ) := if j ∈ s then p else 0
def atom (k : ℕ) (p : ℝ) (j : ℕ) := if j=k then p else 0

namespace Moment

variable {w f g : ℕ → ℝ} {a b c d : ℝ}

lemma plus (hf : Moment w i f a b) (hg : Moment w i g c d) :
    Moment w i (fun j => f j+g j) (a+c) (b+d) :=
  ⟨hf.1.add hg.1,by simpa only [mul_add] using hf.2.add hg.2⟩

lemma minus (hf : Moment w i f a b) (hg : Moment w i g c d) :
    Moment w i (fun j => f j-g j) (a-c) (b-d) :=
  ⟨hf.1.sub hg.1,by simpa only [mul_sub] using hf.2.sub hg.2⟩

lemma block_sum (s : Finset ℕ) (p : ℝ) : HasSum (block s p) (s.card*p) := by
  have hh : HasSum (block s p) (∑ j ∈ s, block s p j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by simp [block,hj])
  have he : (∑ j ∈ s, block s p j) = ∑ _ ∈ s, p :=
    Finset.sum_congr rfl fun j hj => by simp [block,hj]
  simpa only [he,Finset.sum_const,nsmul_eq_mul] using hh

lemma layer (s : Finset ℕ) (i : ℕ) (p a : ℝ) (h : ∀ j ∈ s, w j = a) :
    Moment w i (block s p) (s.card*p) ((a-w i)*(s.card*p)) := by
  have he : (fun j => (w j-w i)*block s p j) = fun j => (a-w i)*block s p j := by
    funext j
    by_cases hj : j ∈ s
    · rw [h j hj]
    simp [block,hj]
  exact ⟨block_sum s p,he.symm ▸ (block_sum s p).mul_left (a-w i)⟩

lemma point (w : ℕ → ℝ) (i k : ℕ) (p : ℝ) :
    Moment w i (atom k p) p ((w k-w i)*p) := by
  have hh := layer {k} i p (w k) (w := w) (by simp)
  have he : block {k} p = atom k p := by ext j; simp [block,atom]
  simpa only [he,Finset.card_singleton,Nat.cast_one,one_mul] using hh

lemma restrict (hf : Moment w i f a b) (ha : a = 2) (hb : b = 4*w i) :
    HasSum f 2 ∧ HasSum (fun j => (w j-w i)*f j) (4*w i) :=
  ⟨ha ▸ hf.1,hb ▸ hf.2⟩

end Moment

variable {w : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

def PointsUp (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, 0 ≤ F i j ∧ (F i j ≠ 0 → w i < w j)

def net (F : ℕ → ℕ → ℝ) (i j : ℕ) := F i j-F j i

def Balance (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (i : ℕ) : Prop :=
  HasSum (net F i) 2 ∧ HasSum (fun j => (w j-w i)*net F i j) (4*w i)

def matrix (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (i j : ℕ) :=
  net F i j / (w j-w i)

lemma back_zero (h : PointsUp w F) (h₁ : w i ≤ w j) : F j i = 0 :=
  Classical.byContradiction fun hh => h₁.not_gt ((h j i).2 hh)

lemma positive (h : PointsUp w F) (i j : ℕ) : 0 ≤ matrix w F i j := by
  unfold matrix net
  rcases le_total (w i) (w j) with hh|hh
  · rw [back_zero h hh,sub_zero]
    exact div_nonneg (h i j).1 (sub_nonneg.mpr hh)
  rw [back_zero h hh]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h j i).1) (sub_nonpos.mpr hh)

lemma symmetric (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (i j : ℕ) :
    matrix w F i j = matrix w F j i := by
  unfold matrix net
  rw [← neg_sub (F i j) (F j i),← neg_sub (w j) (w i),neg_div_neg_eq]

lemma identity (h : PointsUp w F) (i j : ℕ) :
    (w j-w i)*matrix w F i j = net F i j := by
  by_cases hh : w j = w i
  · unfold matrix net
    rw [back_zero h hh.le,back_zero h hh.ge,sub_self,zero_div,mul_zero]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr hh)

def actual (w : ℕ → ℝ) (i : ℕ) := w (i-1)

def Exact (a : ℕ → ℝ) :=
  ∃ M : Coordinates a, ∀ i, HasSum
    (fun j => (a (j+1)-a (i+1))^2*M.C i j) (4*a (i+1))

theorem realize (h : PointsUp w F) (hb : ∀ i, Balance w F i) :
    Exact (actual w) := by
  have h₂ (i : ℕ) : HasSum (fun j => (w j-w i)^2*matrix w F i j) (4*w i) := by
    simp only [pow_two,mul_assoc,identity h]
    exact (hb i).2
  refine ⟨⟨matrix w F,positive h,symmetric w F,?_,fun i => ⟨_,h₂ i,le_rfl⟩⟩,h₂⟩
  intro i
  change HasSum (fun j => (w j-w i)*matrix w F i j) 2
  simpa only [identity h] using (hb i).1

end FlatContainers.Riesz.Ladder
end


/-!
The directed masses move up through the odd levels. The last
odd level sends p to the middle block and q to the final one.
Each subsequent level has m entries. The step sizes obey a
convex recursion that saturates the second moment in every row.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder.Design
open Real Set Filter Topology

variable {m i j : ℕ} (D : Design m)

def c := (m:ℝ)-D.h-1
def u := 2*(D.h:ℝ)+1
def b := 2*D.z/3
def middle := Finset.Ico (D.h+1) m
def last (m : ℕ) := Finset.Ico m (2*m)
def number (m i : ℕ) := (i-m)/m
def weight (m i : ℕ) : ℝ := 4+2*number m i

include D in
lemma mpos : 0 < m := Nat.zero_lt_of_lt D.size
include D in
lemma mp : 0 < (m:ℝ) := by exact_mod_cast D.mpos
lemma ub : D.u < D.b := D.rise
lemma bz : D.b < D.z := by unfold b; linarith only [D.top]
lemma un : 0 ≤ D.u := by unfold u; positivity
lemma bn : 0 ≤ D.b := D.un.trans D.ub.le
lemma count_c : (D.middle.card:ℝ) = D.c := by
  rw [middle,Nat.card_Ico,Nat.cast_sub (show D.h+1 ≤ m from D.size)]
  unfold c
  push_cast
  ring
lemma cn : 0 ≤ D.c := D.count_c ▸ Nat.cast_nonneg _
lemma cp (hi : D.h < i) (hi' : i < m) : 0 < D.c := by
  have hh : (D.h:ℝ)+1 < m := by exact_mod_cast (show D.h+1 < m by omega)
  unfold c
  linarith only [hh]

lemma c_mul : D.c*(D.p/D.c) = D.p := by
  rcases D.cn.eq_or_lt with h|h
  · have hs : D.z-D.u ≠ 0 := sub_ne_zero.mpr (D.ub.trans D.bz).ne'
    have hh : D.p*(D.z-D.u) = 2*D.c*D.z := D.mid
    rw [← h,mul_zero,zero_mul] at hh
    rw [← h,zero_mul]
    exact ((mul_eq_zero.mp hh).resolve_right hs).symm
  exact mul_div_cancel₀ _ h.ne'

lemma c_mul' : D.c*((D.p/D.c+2)/m) = (D.p+2*D.c)/m := by
  rw [← mul_div_assoc,mul_add,D.c_mul,mul_comm D.c]

lemma last_card (m : ℕ) : ((last m).card:ℝ) = m := by
  rw [last,Nat.card_Ico,show 2*m-m=m by omega]

lemma number_zero (hi : i < 2*m) : number m i = 0 := by
  unfold number
  exact Nat.div_eq_of_lt (by omega)

lemma number_shift (hm : 0 < m) (hi : m ≤ i) :
    number m (i+m) = number m i + 1 := by
  unfold number
  rw [show i+m-m=i-m+m by omega,Nat.add_div_right _ hm]

def paid := (D.z-D.u)*(D.q/m)+(D.z-D.b)*((D.p+2*D.c)/m)

lemma received : D.q/m + (D.p+2*D.c)/m = 2 := by
  rw [← add_div,div_eq_iff D.mp.ne']
  unfold c
  linarith only [D.sum]

lemma paid_le : D.paid ≤ 2*D.z := by
  have h₁ := mul_nonneg D.un (div_nonneg D.aux D.mp.le)
  have h₂ := mul_nonneg D.bn
    (div_nonneg (add_nonneg D.pos (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.cn)) D.mp.le)
  unfold paid
  linarith only [h₁,h₂,congrArg (fun t => D.z*t) D.received]

def jump : ℕ → ℝ
  | 0 => D.z-D.paid/4
  | 1 => 2*D.z/3
  | n+2 => (2*jump (n+1)+(n+2)*jump n)/(n+4)

def height : ℕ → ℝ
  | 0 => D.z
  | n+1 => height n+D.jump n

lemma jump_ge (n : ℕ) : 1 ≤ D.jump n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [jump]
    linarith only [D.top,D.paid_le]
  | one =>
    rw [jump]
    linarith only [D.top]
  | more n h₁ h₂ =>
    rw [jump,le_div_iff₀ (by positivity)]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)]

lemma height_ge (n : ℕ) : D.z+n ≤ D.height n := by
  induction n with
  | zero => simp [height]
  | succ n ih =>
    rw [height,Nat.cast_succ]
    linarith only [ih,D.jump_ge n]

lemma height_mono : Monotone D.height := by
  apply monotone_nat_of_le_succ
  intro n
  rw [height]
  linarith only [D.jump_ge n]

lemma bill (n : ℕ) :
    (4+2*((n:ℝ)+1))*D.jump (n+1)+(4+2*n)*D.jump n = 4*D.height (n+1) := by
  induction n with
  | zero =>
    norm_num [height,jump]
    ring
  | succ n ih =>
    have h : ((n:ℝ)+4)*D.jump (n+2) = 2*D.jump (n+1)+(n+2)*D.jump n := by
      rw [jump,mul_div_cancel₀ _ (by positivity)]
    rw [height,Nat.cast_succ]
    linarith only [ih,h]

def level (i : ℕ) : ℝ :=
  if i ≤ D.h then 2*i+1 else if i < m then D.b else D.height (number m i)

lemma first (hi : i ≤ D.h) : D.level i = 2*i+1 := by rw [level,ite_eq_left hi]
lemma hub : D.level D.h = D.u := D.first le_rfl
lemma between (hi : D.h < i) (hi' : i < m) : D.level i = D.b := by
  rw [level,ite_eq_right (not_le.mpr hi),ite_eq_left hi']
lemma after (hi : m ≤ i) : D.level i = D.height (number m i) := by
  have := D.size
  rw [level,ite_eq_right (by omega),ite_eq_right (not_lt.mpr hi)]
lemma here (hi : m ≤ i) (hi' : i < 2*m) : D.level i = D.z := by
  rw [D.after hi,number_zero hi',height]
lemma shift (hi : m ≤ i) : D.level (i+m) = D.level i+D.jump (number m i) := by
  rw [D.after (by omega),D.after hi,number_shift D.mpos hi,height]

lemma monotone : Monotone D.level := by
  intro i j h
  have hl (k : ℕ) (hk : k ≤ D.h) : D.level k ≤ D.u := by
    rw [D.first hk,u]
    gcongr
  have hr (k : ℕ) (hk : m ≤ k) : D.z ≤ D.level k := by
    rw [D.after hk]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (D.height_ge _)
  rcases le_or_gt m i with hi|hi
  · rw [D.after hi,D.after (hi.trans h)]
    exact D.height_mono (Nat.div_le_div_right (Nat.sub_le_sub_right h _))
  rcases le_or_gt j D.h with hj|hj
  · rw [D.first (h.trans hj),D.first hj]
    gcongr
  have hi' : D.level i ≤ D.b := by
    rcases le_or_gt i D.h with ha|ha
    · exact (hl i ha).trans D.ub.le
    exact (D.between ha hi).le
  rcases lt_or_ge j m with hb|hb
  · exact hi'.trans_eq (D.between hj hb).symm
  exact hi'.trans (D.bz.le.trans (hr _ hb))

lemma diverges : Tendsto D.level atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro r
  obtain ⟨n,hn⟩ := exists_nat_ge r
  filter_upwards [eventually_ge_atTop (m+n*m)] with i hi
  rw [D.after (by omega)]
  have he : n ≤ number m i := (Nat.le_div_iff_mul_le D.mpos).mpr (by omega)
  exact (hn.trans (Nat.cast_le.mpr he)).trans
    ((le_add_of_nonneg_left (by linarith only [D.top])).trans (D.height_ge _))

def flow (i : ℕ) : ℕ → ℝ :=
  if i < D.h then atom (i+1) (2*(i+1))
  else if i = D.h then
    fun j => block D.middle (D.p/D.c) j + block (last m) (D.q/m) j
  else if i < m then block (last m) ((D.p/D.c+2)/m)
  else atom (i+m) (weight m i)

lemma up : PointsUp D.level D.flow := by
  intro i j
  have hp := D.pos
  have hc := D.cn
  have hq := D.aux
  have hm := D.mp
  have hb (h : j ∈ last m) : D.level j = D.z :=
    D.here (Finset.mem_Ico.mp h).1 (Finset.mem_Ico.mp h).2
  rcases lt_or_ge i D.h with hi|hi
  · rw [flow,ite_eq_left hi,atom]
    split_ifs with he
    · subst j
      refine ⟨by positivity,fun _ => ?_⟩
      rw [D.first hi.le,D.first (show i+1 ≤ D.h from hi)]
      push_cast
      linarith
    simp
  rw [flow,ite_eq_right (not_lt.mpr hi)]
  rcases hi.eq_or_lt with he|he
  · subst i
    rw [ite_eq_left rfl,D.hub]
    by_cases hj : j ∈ D.middle
    · obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
      have hh : j ∉ last m := fun h => h₂.not_ge (Finset.mem_Ico.mp h).1
      rw [D.between h₁ h₂,block,block,ite_eq_left hj,ite_eq_right hh]
      exact ⟨by positivity,fun _ => D.ub⟩
    rw [block,block,ite_eq_right hj,zero_add]
    split_ifs with h
    · rw [hb h]
      exact ⟨by positivity,fun _ => D.ub.trans D.bz⟩
    simp
  rw [ite_eq_right he.ne']
  rcases lt_or_ge i m with ih|ih
  · rw [ite_eq_left ih,block,D.between he ih]
    split_ifs with h
    · rw [hb h]
      exact ⟨by positivity,fun _ => D.bz⟩
    simp
  rw [ite_eq_right (not_lt.mpr ih),atom]
  split_ifs with hh
  · subst j
    rw [D.shift ih]
    exact ⟨by unfold weight; positivity,fun _ => by linarith only [D.jump_ge (number m i)]⟩
  simp

end FlatContainers.Riesz.Ladder.Design
end


/-!
Incoming mass at each vertex, split by its spectral position.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder.Design
open Real Set Filter Topology

variable {m i j : ℕ} (D : Design m)

lemma back_low (hi : i ≤ D.h) :
    (fun j => D.flow j i) = atom (i-1) (2*i) := by
  have hm := D.size
  have h₁ : i ∉ D.middle := fun h => hi.not_gt (Finset.mem_Ico.mp h).1
  have h₂ : i ∉ last m := fun h => (hi.trans_lt hm).not_ge (Finset.mem_Ico.mp h).1
  funext j
  by_cases he : i = j+1
  · have hh : j < D.h := by omega
    subst i
    rw [flow,ite_eq_left hh]
    simp [atom]
  have hw : atom (i-1) (2*i) j = 0 := by
    unfold atom
    split_ifs with h
    · simp [show i=0 by omega]
    rfl
  rw [hw]
  rw [flow]
  split_ifs <;> simp [atom,block,he,h₁,h₂,show i ≠ j+m by omega]

lemma back_middle (hi : D.h < i) (hi' : i < m) :
    (fun j => D.flow j i) = atom D.h (D.p/D.c) := by
  have h₁ : i ∈ D.middle := Finset.mem_Ico.mpr ⟨hi,hi'⟩
  have h₂ : i ∉ last m := fun h => hi'.not_ge (Finset.mem_Ico.mp h).1
  funext j
  by_cases he : j = D.h
  · subst j
    simp [flow,block,atom,h₁,h₂]
  rw [atom,ite_eq_right he]
  rcases lt_or_ge j D.h with hj|hj
  · rw [flow,ite_eq_left hj,atom,ite_eq_right (by omega)]
  rw [flow,ite_eq_right (not_lt.mpr hj),ite_eq_right he]
  split_ifs <;> simp [block,h₂,atom,show i ≠ j+m by omega]

lemma back_last (hi : m ≤ i) (hi' : i < 2*m) :
    (fun j => D.flow j i) = fun j =>
      atom D.h (D.q/m) j + block D.middle ((D.p/D.c+2)/m) j := by
  have hm := D.size
  have h₁ : i ∉ D.middle := fun h => hi.not_gt (Finset.mem_Ico.mp h).2
  have h₂ : i ∈ last m := Finset.mem_Ico.mpr ⟨hi,hi'⟩
  funext j
  by_cases he : j = D.h
  · subst j
    have hh : D.h ∉ D.middle := by simp [middle]
    simp [flow,block,atom,h₁,h₂,hh]
  rw [atom,ite_eq_right he,zero_add]
  rcases lt_or_ge j D.h with hj|hj
  · have hh : j ∉ D.middle := fun h => hj.not_ge (Nat.le_of_succ_le (Finset.mem_Ico.mp h).1)
    rw [flow,ite_eq_left hj,atom,ite_eq_right (by omega),block,ite_eq_right hh]
  rw [flow,ite_eq_right (not_lt.mpr hj),ite_eq_right he]
  rcases lt_or_ge j m with h|h
  · have hh : j ∈ D.middle := Finset.mem_Ico.mpr ⟨by omega,h⟩
    rw [ite_eq_left h,block,block,ite_eq_left h₂,ite_eq_left hh]
  have hh : j ∉ D.middle := fun h' => h.not_gt (Finset.mem_Ico.mp h').2
  rw [ite_eq_right (not_lt.mpr h),atom,ite_eq_right (by omega),block,ite_eq_right hh]

lemma back_tail (hi : 2*m ≤ i) :
    (fun j => D.flow j i) = atom (i-m) (weight m (i-m)) := by
  have hm := D.size
  have h₁ : i ∉ D.middle := fun h => (show m ≤ i by omega).not_gt (Finset.mem_Ico.mp h).2
  have h₂ : i ∉ last m := fun h => hi.not_gt (Finset.mem_Ico.mp h).2
  funext j
  by_cases he : j = i-m
  · subst j
    rw [flow,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    simp [atom,show i-m+m=i by omega]
  rw [atom,ite_eq_right he]
  rcases lt_or_ge j D.h with hj|hj
  · rw [flow,ite_eq_left hj,atom,ite_eq_right (by omega)]
  rw [flow,ite_eq_right (not_lt.mpr hj)]
  split_ifs <;> simp [block,h₁,h₂,atom,show i ≠ j+m by omega]

end FlatContainers.Riesz.Ladder.Design
end


/-!
Verification of the two infinite row identities. Each row has
finite support, including the blocks at the two terminal values.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder.Design
open Real Set Filter Topology

variable {m i j : ℕ} (D : Design m)

lemma combine {a b c d : ℝ} (hf : Moment D.level i (D.flow i) a b)
    (hg : Moment D.level i (fun j => D.flow j i) c d)
    (hx : a-c=2) (hy : b-d = 4*D.level i) : Balance D.level D.flow i :=
  Moment.restrict (hf.minus hg) hx hy

lemma last_layer (i : ℕ) (p : ℝ) :
    Moment D.level i (block (last m) (p/m)) p ((D.z-D.level i)*p) := by
  have hh := Moment.layer (last m) i (p/m) D.z (w := D.level)
    (fun _ h => D.here (Finset.mem_Ico.mp h).1 (Finset.mem_Ico.mp h).2)
  rw [last_card,mul_div_cancel₀ _ D.mp.ne'] at hh
  exact hh

lemma mid_layer (i : ℕ) (p : ℝ) :
    Moment D.level i (block D.middle p) (D.c*p) ((D.b-D.level i)*(D.c*p)) := by
  rw [← D.count_c]
  exact Moment.layer D.middle i p D.b (w := D.level)
    (fun _ h => D.between (Finset.mem_Ico.mp h).1 (Finset.mem_Ico.mp h).2)

lemma back_first (hi : i ≤ D.h) :
    Moment D.level i (fun j => D.flow j i) (2*i) (-4*i) := by
  rw [D.back_low hi]
  have he : (D.level (i-1)-D.level i)*(2*i) = -4*i := by
    by_cases h : i = 0
    · subst i
      simp
    rw [D.first (by omega),D.first hi,Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one]
    ring
  exact he ▸ Moment.point D.level i (i-1) (2*i)

lemma low (hi : i < D.h) : Balance D.level D.flow i := by
  have hh : D.flow i = atom (i+1) (2*(i+1)) := by rw [flow,ite_eq_left hi]
  have hf := Moment.point D.level i (i+1) (2*(i+1))
  rw [← hh] at hf
  refine D.combine hf (D.back_first hi.le) (by ring) ?_
  rw [D.first hi.le,D.first (show i+1 ≤ D.h from hi)]
  push_cast
  linarith

lemma central : Balance D.level D.flow D.h := by
  have hf := (D.mid_layer D.h (D.p/D.c)).plus (D.last_layer D.h D.q)
  rw [D.c_mul] at hf
  have hh : D.flow D.h = (fun j =>
      block D.middle (D.p/D.c) j + block (last m) (D.q/m) j) := by simp [flow]
  rw [← hh] at hf
  refine D.combine hf (D.back_first le_rfl) (by linarith only [D.sum]) ?_
  rw [D.hub]
  unfold b u
  linarith only [D.cost]

lemma mid_row (hi : D.h < i) (hi' : i < m) : Balance D.level D.flow i := by
  have hg := Moment.point D.level i D.h (D.p/D.c)
  rw [← D.back_middle hi hi'] at hg
  have hf := D.last_layer i (D.p/D.c+2)
  have he : D.flow i = block (last m) ((D.p/D.c+2)/m) := by
    rw [flow,ite_eq_right (not_lt.mpr hi.le),ite_eq_right hi.ne',ite_eq_left hi']
  rw [← he] at hf
  refine D.combine hf hg (by ring) ?_
  have h : (D.z-D.u)*(D.p/D.c) = 2*D.z := by
    apply mul_right_cancel₀ (D.cp hi hi').ne'
    rw [mul_assoc,div_mul_cancel₀ _ (D.cp hi hi').ne']
    unfold u c
    linarith only [D.mid]
  rw [D.hub,D.between hi hi']
  unfold b
  linarith only [h]

lemma forward (hi : m ≤ i) :
    Moment D.level i (D.flow i) (weight m i) (D.jump (number m i)*weight m i) := by
  have := D.size
  rw [flow,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (not_lt.mpr hi)]
  have hh := Moment.point D.level i (i+m) (weight m i)
  rwa [D.shift hi,add_sub_cancel_left] at hh

lemma end_block (hi : m ≤ i) (hi' : i < 2*m) : Balance D.level D.flow i := by
  have hg := (Moment.point D.level i D.h (D.q/m)).plus
    (D.mid_layer i ((D.p/D.c+2)/m))
  rw [D.c_mul',← D.back_last hi hi'] at hg
  have he : weight m i = 4 := by simp [weight,number_zero hi']
  refine D.combine (D.forward hi) hg (by rw [D.received,he]; norm_num) ?_
  rw [he,D.here hi hi',D.hub,number_zero hi',jump]
  unfold paid
  ring

lemma final_rows (hi : 2*m ≤ i) : Balance D.level D.flow i := by
  have hh : m ≤ i-m := by omega
  have hg := Moment.point D.level i (i-m) (weight m (i-m))
  rw [← D.back_tail hi] at hg
  have h₁ : weight m i = weight m (i-m)+2 := by
    have h := number_shift D.mpos hh
    rw [Nat.sub_add_cancel (by omega : m ≤ i)] at h
    rw [weight,weight,h]
    push_cast
    ring
  have h₂ := D.shift hh
  rw [Nat.sub_add_cancel (by omega : m ≤ i)] at h₂
  refine D.combine (D.forward (by omega)) hg (by linarith only [h₁]) ?_
  have hs := number_shift D.mpos hh
  rw [Nat.sub_add_cancel (by omega : m ≤ i)] at hs
  rw [h₂,D.after hh,h₁,hs]
  have he := D.bill (number m (i-m))
  rw [height] at he
  unfold weight
  linarith only [he]

theorem rows (i : ℕ) : Balance D.level D.flow i := by
  rcases lt_trichotomy i D.h with h|h|h
  · exact D.low h
  · subst i
    exact D.central
  rcases lt_or_ge i m with hi|hi
  · exact D.mid_row h hi
  rcases lt_or_ge i (2*m) with ht|ht
  · exact D.end_block hi ht
  exact D.final_rows ht

end FlatContainers.Riesz.Ladder.Design
end


/-!
Sharp finite-rank comparison within the abstract coordinate model.
The lower examples have a full infinite nondecreasing spectrum,
diverge to infinity and carry the same two coordinate identities
as those used to prove Yang's inequalities.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n i j m : ℕ} {x z t : ℝ}

def Class (a : ℕ → ℝ) :=
  a 1 = 1 ∧ Monotone a ∧ Tendsto a atTop atTop ∧ Nonempty (Coordinates a)

def values (m : ℕ) : Set ℝ :=
  {z | ∃ a : ℕ → ℝ, Class a ∧ a (m+1) = z}

lemma example_level (D : Design m) :
    Class (actual D.level) ∧ actual D.level (m+1) = D.z := by
  obtain ⟨M,_⟩ := realize D.up D.rows
  refine ⟨⟨?_,?_,?_,⟨M⟩⟩,?_⟩
  · change D.level 0 = 1
    rw [D.first (Nat.zero_le _)]
    norm_num
  · exact fun _ _ h => D.monotone (Nat.sub_le_sub_right h _)
  · have hh : Tendsto (fun n : ℕ => n-1) atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      filter_upwards [eventually_ge_atTop (k+1)] with n hn
      omega
    exact D.diverges.comp hh
  · exact D.here le_rfl (show m < 2*m by have := D.mpos; omega)

lemma class_admissible (ha : Class a) (m : ℕ) : Admissible a m := by
  refine ⟨by rw [ha.1]; norm_num,?_⟩
  exact fun n _ => polynomial_of_coordinates ha.2.2.2.some (fun _ _ _ hij => ha.2.1 hij) n

theorem coordinate_maximum (hm : 1 ≤ m) : IsGreatest (values m) (root m) := by
  constructor
  · obtain ⟨D,hD⟩ := design hm
    obtain ⟨hh,hz⟩ := example_level D
    exact ⟨_,hh,hz.trans hD⟩
  · rintro z ⟨a,ha,rfl⟩
    exact (maximum hm).2 ⟨a,class_admissible ha m,ha.2.1,ha.1,rfl⟩

def exactValues (m : ℕ) : Set ℝ :=
  {z | ∃ a : ℕ → ℝ, Class a ∧ Exact a ∧ a (m+1) = z}

theorem exact_maximum (hm : 1 ≤ m) : IsGreatest (exactValues m) (root m) := by
  constructor
  · obtain ⟨D,hD⟩ := design hm
    obtain ⟨hh,hz⟩ := example_level D
    exact ⟨_,hh,realize D.up D.rows,hz.trans hD⟩
  · rintro z ⟨a,ha,_,rfl⟩
    exact (coordinate_maximum hm).2 ⟨a,ha,rfl⟩

theorem optimal_limit :
    Tendsto (fun m => sSup (values m)/(m:ℝ)) atTop (𝓝 (9/4)) := by
  apply asymptotic.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  rw [(coordinate_maximum hm).csSup_eq]
  have hh : IsGreatest (ratios m) (root m / m) := by
    refine ⟨⟨_,(maximum hm).1,rfl⟩,?_⟩
    rintro r ⟨z,hz,rfl⟩
    exact div_le_div_of_nonneg_right ((maximum hm).2 hz) (Nat.cast_nonneg _)
  exact hh.csSup_eq

end FlatContainers.Riesz.Ladder
#print axioms FlatContainers.Riesz.Ladder.Design.rows
#print axioms FlatContainers.Riesz.Ladder.example_level
#print axioms FlatContainers.Riesz.Ladder.coordinate_maximum
#print axioms FlatContainers.Riesz.Ladder.exact_maximum
#print axioms FlatContainers.Riesz.Ladder.optimal_limit
#print axioms FlatContainers.Plane.Dirichlet.Odd.finite_ratio
end

