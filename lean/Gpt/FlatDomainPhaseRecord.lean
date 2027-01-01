import Gpt.FlatDomainPhasePower

/-!
The record test on an integer grid. This discrete argument retains a whole
interval of strict inequalities below a record. In particular it handles the
closed count even when the end of the interval is a multiple eigenvalue.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset
open Set (Icc)

namespace Ladder
variable (L : Ladder) {u v w y d c : ℝ} {x : ℕ}

lemma slide (h : u ≤ v) (hc : 0 ≤ c) :
    L.mean (u+c)-L.mean u ≤ L.mean (v+c)-L.mean v := by
  rcases le_total (u+c) v with h'|h'
  · have hh := mul_le_mul_of_nonneg_right
      (show (L.n (u+c):ℝ) ≤ L.n v by exact_mod_cast L.n_mono h') hc
    linarith only [L.secant (u+c) u,L.secant v (v+c),hh]
  · have hh := mul_le_mul_of_nonneg_right
      (show (L.n v:ℝ) ≤ L.n (u+c) by exact_mod_cast L.n_mono h') (sub_nonneg.mpr h)
    linarith only [L.secant v u,L.secant (u+c) (v+c),hh]

lemma extend (h : u+c ≤ v) (hc : 0 ≤ c) :
    (v-u)*(L.mean (u+c)-L.mean u) ≤ c*(L.mean v-L.mean u) := by
  have ha := mul_le_mul_of_nonneg_left (L.secant (u+c) u) (sub_nonneg.mpr h)
  have hb := mul_le_mul_of_nonneg_left (L.secant (u+c) v) hc
  linarith only [ha,hb]

def Record (x : ℕ) (d : ℝ) :=
  ∀ j : ℕ, j ≤ x → 4*d*((x:ℝ)-j) ≤ L.loss (4*x)-L.loss (4*j)

variable {L}

lemma Record.shift (hr : L.Record x d) (hd : 6 ≤ d) (hy : y+1 ≤ x)
    (hy' : (x:ℝ)-y ≤ d) (hc : c ∈ Icc 0 (4*y)) :
    ∃ j : ℕ, 4*y-c ≤ 4*j ∧ 4*j+c ≤ 4*x ∧ (j:ℝ) < x ∧
      L.mean (4*x)-L.mean (4*j) ≤ (4*x-4*j)*(y-c/8-2) := by
  let j := ⌈y-c/4⌉₊
  have h₀ : 0 ≤ y-c/4 := by linarith [hc.2]
  have h₁ : y-c/4 ≤ (j:ℝ) := Nat.le_ceil _
  have h₂ : (j:ℝ) < y-c/4+1 := Nat.ceil_lt_add_one h₀
  have hj : (j:ℝ) < x := by linarith [hc.1]
  refine ⟨j,by linarith,by linarith,hj,?_⟩
  have hh := hr j (by exact_mod_cast hj.le)
  unfold loss at hh
  have hm : ((x:ℝ)+j)/2-d ≤ y-c/8-2 := by linarith
  linarith only [hh,mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 4*(x:ℝ)-4*j by linarith only [hj])]

lemma Record.capped (hr : L.Record x d) (hd : 6 ≤ d) (hy : y+1 ≤ x)
    (hy' : (x:ℝ)-y ≤ d) (hc : c ∈ Icc 0 (4*y)) :
    L.eval (4*y) (fun u => min u c) + c ≤ weyl.eval (4*y) (fun u => min u c) := by
  obtain ⟨j,h₁,h₂,hj,hj'⟩ := hr.shift hd hy hy' hc
  have he := L.extend h₂ hc.1
  have hl := L.slide h₁ hc.1
  rw [sub_add_cancel] at hl
  have hp : 0 < 4*(x:ℝ)-4*j := by linarith
  have hh := mul_le_mul_of_nonneg_left hj' hc.1
  have hb : L.mean (4*y)-L.mean (4*y-c) ≤ c*(y-c/8-2) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [he,mul_le_mul_of_nonneg_left hl hp.le,hh]
  rw [L.cap hc.1]
  linarith only [hb,weyl_cap hc.1 hc.2]

lemma Record.count (hr : L.Record x d) (hd : 6 ≤ d) (hy₀ : 0 ≤ y)
    (hy : y+1 ≤ x) (hy' : (x:ℝ)-y ≤ d) : (L.n (4*y):ℝ) ≤ y-2 := by
  obtain ⟨j,h₁,_,hj,hj'⟩ := hr.shift hd hy hy' (c:=0) ⟨le_rfl,by positivity⟩
  have hp : 0 < 4*(x:ℝ)-4*j := by linarith
  have h : (L.n (4*y):ℝ) ≤ L.n (4*j) := by
    exact_mod_cast L.n_mono (show 4*y ≤ 4*j by linarith)
  refine h.trans ((mul_le_mul_iff_left₀ hp).mp ?_)
  linarith only [L.secant (4*j) (4*x),hj']

def GlobalFirst (L : Ladder) := ∀ E : ℝ, 0 ≤ E → L.mean E ≤ weyl.mean E

theorem Record.all_orders (hr : L.Record x d) (hg : L.GlobalFirst) (hd : 6 ≤ d)
    (hy₀ : 0 < y) (hy : y+1 ≤ x) (hy' : (x:ℝ)-y ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    L.moment s (4*y) < weyl.moment s (4*y) := by
  have hp : 0 < 4*y := by positivity
  rcases hs.eq_or_lt with rfl|hs
  · rw [L.moment_zero,weyl.moment_zero]
    linarith only [(weyl_n hp.le).2,hr.count hd hy₀.le hy hy']
  have hm : L.mean (4*y) < weyl.mean (4*y) := by
    have hh := hr.capped hd hy hy' (c:=4*y) ⟨hp.le,le_rfl⟩
    rw [L.cap hp.le,weyl.cap hp.le,sub_self,L.mean_zero,weyl.mean_zero] at hh
    linarith
  rcases le_total s 1 with h|h
  · apply small_powers hp.le hs h _ hm
    intro c hc
    have hh := hr.capped hd hy hy' hc
    rw [L.cap hc.1,weyl.cap hc.1] at hh
    linarith only [hh,hc.1]
  exact large_powers hp.le h (fun t ht => hg t ht.1) hm

end Ladder
end FlatContainers.Phase

