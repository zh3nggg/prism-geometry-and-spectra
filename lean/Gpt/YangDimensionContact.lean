import Gpt.YangDimensionPeak
import Gpt.YangDimensionMoment

/-!
An exact contact formula. A prefix maximizing a terminal coordinate
also minimizes the clipped quadratic sum at its associated threshold.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Window

open Energy

variable {t u z : ℝ}

def share (c : ℝ) := (2+c)/(2*(1+c))
def ratio (c : ℝ) := c/(2+c)
def threshold (c z : ℝ) := share c * z

lemma share_pos (hc : 0 < c) : 0 < share c := by unfold share; positivity
lemma share_lt (hc : 0 < c) : share c < 1 := by
  rw [share,div_lt_one (by positivity)]
  linarith

lemma ratio_pos (hc : 0 < c) : 0 < ratio c := by unfold ratio; positivity

lemma Peak.range (hc : 0 < c) (hp : Peak c n a) (hn : 0 < n) :
    1 < threshold c (a n) ∧ threshold c (a n) < a n := by
  constructor
  · have hh := mul_le_mul_of_nonneg_left (hp.floor hc hn) (share_pos hc).le
    apply lt_of_lt_of_le _ hh
    unfold share
    field_simp
    linarith
  exact mul_lt_of_lt_one_left (hp.good.pos n) (share_lt hc)

lemma complete (hc : 0 < c) (a : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    cost c a n z = (1+c)*(quad a n (threshold c z) -
      n*(ratio c)^2 * threshold c z ^ 2) := by
  rw [expansion,quad,threshold,share,ratio]
  field_simp
  ring

lemma clipped (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    quad (cap a t) n t = riesz a n t := by
  rw [← inside (show ∀ i < n, cap a t i ≤ t from fun _ _ => min_le_right _ _)]
  apply sum_congr rfl
  intro i _
  unfold cap
  rcases le_total t (a i) with h | h
  · rw [min_eq_right h,sub_self,max_eq_right (sub_nonpos.mpr h), max_self]
  rw [min_eq_left h]

lemma discard (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    riesz a n t ≤ quad a n t := by
  induction n with
  | zero => simp [riesz,quad,prefixSum]
  | succ n ih =>
    rw [riesz_step,quad_step]
    apply add_le_add ih
    rcases le_total (a n) t with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
    rw [max_eq_right (sub_nonpos.mpr h),sq,zero_mul]
    exact sq_nonneg _

lemma Peak.lower (hc : 0 < c) (hp : Peak c n a) (hn : 0 < n) (hb : Relaxed c b) :
    n*(ratio c)^2 * threshold c (a n) ^ 2 ≤ riesz b n (threshold c (a n)) := by
  obtain ⟨hl,hu⟩ := hp.range hc hn
  have hh := hp.cannot_raise hn (cap_ok hb hl.le)
    (fun _ _ => (min_le_right _ _).trans hu.le)
  rw [complete hc,clipped] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (show 0 < 1+c by positivity))

lemma Peak.contact (hc : 0 < c) (hp : Peak c n a) (hn : 0 < n) :
    riesz a n (threshold c (a n)) = n*(ratio c)^2 * threshold c (a n) ^ 2 := by
  have hh := hp.active hn
  rw [← cost_eq,complete hc] at hh
  exact le_antisymm ((discard _ _ _).trans_eq
    (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))))
    (hp.lower hc hn hp.good)

lemma Peak.capped (hc : 0 < c) (hp : Peak c n a) (hn : 0 < n) :
    ∀ i < n, a i ≤ threshold c (a n) := by
  obtain ⟨hl,hu⟩ := hp.range hc hn
  have hh : cost c (cap a (threshold c (a n))) n (a n) = 0 := by
    rw [complete hc,clipped,hp.contact hc hn,sub_self,mul_zero]
  have hb := end_ok (cap_ok hp.good hl.le) hn
    (fun _ _ => (min_le_right _ _).trans hu.le) hh.le
  intro i hi
  have he := hp.unique hc hb (end_eq _ _ le_rfl).symm i hi.le
  rw [start_eq _ _ hi] at he
  exact he.trans_le (min_le_right _ _)

lemma Peak.lt (hc : 0 < c) (hp : Peak c m a) (hq : Peak c n b) (hm : 0 < m)
    (hi : m < n) : a m < b n := by
  apply lt_of_le_of_ne ((hp.good.mono hi.le).trans (hq.upper _ hp.good))
  intro he
  have hh : Peak c n a := ⟨hp.good, fun d hd =>
    (hq.upper _ hd).trans (he.ge.trans (hp.good.mono hi.le))⟩
  have hu := hh.capped hc (hm.trans hi) m hi
  exact hu.not_gt ((hh.range hc (hm.trans hi)).2.trans_le ((hq.upper _ hp.good).trans he.ge))

def point (c : ℝ) (n : ℕ) (z : ℝ) := n * ratio c ^ 2 / threshold c z ^ (2/c)

lemma point_eq (c : ℝ) (n : ℕ) (ht : 0 < threshold c z) :
    n*ratio c ^ 2 * threshold c z ^ 2 / threshold c z ^ exponent c = point c n z := by
  rw [exponent,Real.rpow_add ht, Real.rpow_two, point]
  field_simp

lemma Peak.point_eq (hc : 0 < c) (hp : Peak c n a) (hn : 0 < n) :
    mean c a n (threshold c (a n)) = point c n (a n) := by
  rw [mean,hp.contact hc hn]
  exact Window.point_eq c n (zero_lt_one.trans (hp.range hc hn).1)

lemma Peak.minimizes (hc : 0 < c) (hp : Peak c n a) (hn : 0 < n)
    (hb : Relaxed c b) : point c n (a n) ≤ mean c b n (threshold c (a n)) := by
  have ht := zero_lt_one.trans (hp.range hc hn).1
  rw [← Window.point_eq c n ht]
  exact div_le_div_of_nonneg_right (hp.lower hc hn hb) (by positivity)

lemma Peak.point_lt (hc : 0 < c) (hp : Peak c m a) (hq : Peak c n b) (hm : 0 < m)
    (hi : m < n) : point c m (a m) < point c n (b n) := by
  have hh := hp.minimizes hc hm hq.good
  have ht := mul_lt_mul_of_pos_left (hp.lt hc hq hm hi) (share_pos hc)
  have he := (hp.range hc hm).1
  have hu := (hq.range hc (hm.trans hi)).2
  rw [← hq.point_eq hc (hm.trans hi)]
  exact (hh.trans (more c b (zero_lt_one.trans he) hi.le)).trans_lt
    (increasing hc hq.good n ⟨he.le,(ht.trans hu).le⟩ ⟨(he.trans ht).le,hu.le⟩ ht)

end Window

end FlatContainers.Yang
end
