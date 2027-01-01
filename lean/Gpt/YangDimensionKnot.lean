import Gpt.YangDimensionMoment

/-!
Limit of the Riesz mean at the spectral knots from the discrete
energy identity. Only the leading power of a fixed sequence is needed.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Window

open Energy

variable {K t : ℝ}

def factor (c : ℝ) := c^2/((1+c)*(2+c))
def price (c K : ℝ) := factor c / K ^ (2/c)

lemma factor_pos (hc : 0 < c) : 0 < factor c := by unfold factor; positivity

lemma power_cancel (hc : 0 < c) (hn : 0 < n) :
    ((n:ℝ)^(c/2)) ^ (2/c) = n := by
  rw [← Real.rpow_mul (by positivity),show c/2*(2/c)=1 by field_simp, Real.rpow_one]

lemma knot_scale (hn : 0 < n) (c : ℝ) :
    (n:ℝ)^(2+c) = (n:ℝ)^2 * ((n:ℝ)^(c/2))^2 := by
  rw [Real.rpow_add (by positivity),Real.rpow_two,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rw [show (c/2)*(↑(2:ℕ):ℝ) = c by norm_num]

lemma powers (hc : 0 < c) (ht : 0 < t) (hn : 0 < n) :
    (t/(n:ℝ)^(c/2)) ^ exponent c =
      t ^ exponent c / (n*((n:ℝ)^(c/2))^2) := by
  rw [Real.div_rpow ht.le (by positivity), exponent, Real.rpow_add
    (Real.rpow_pos_of_pos (show (0:ℝ) < n by positivity) (c/2)), Real.rpow_two,
    power_cancel hc hn, mul_comm]

def objective (c u v g : ℝ) :=
  (u^2 - 2*v*u + (2+c)*v^2/2 - g/2) / u ^ exponent c

lemma value (hc : 0 < c) (ha : Relaxed c a) (hn : 0 < n) :
    mean c a n (a n) =
      objective c (normalized c a n) (prefixSum a n/(n:ℝ)^(1+c/2))
        (energy c a n/(n:ℝ)^(2+c)) := by
  have hp := ha.pos n
  rw [mean,inside (fun _ hi => ha.mono hi.le),objective,normalized,
    powers hc hp hn,inverse_scale hn,knot_scale hn,quad,energy]
  field_simp
  ring

lemma objective_value (hc : 0 < c) (hK : 0 < K) {v G : ℝ}
    (h₁ : K = (2+c)/2*v) (h₂ : v^2 = 2*(1+c)*G/(c*(2+c))) :
    objective c K v G = price c K := by
  have hv : v = 2*K/(2+c) := by
    apply (eq_div_iff (by positivity)).2
    linarith only [h₁]
  have hg : G = c*(2+c)*v^2/(2*(1+c)) := by
    apply (eq_div_iff (by positivity)).2
    linarith only [(eq_div_iff (by positivity)).mp h₂]
  rw [objective,hg,hv,price,factor,exponent,Real.rpow_add hK,Real.rpow_two]
  field_simp
  ring

lemma knot_limit (hc : 0 < c) (ha : Relaxed c a) (hK : 0 < K) (hk : law c a K) :
    Tendsto (fun n => mean c a n (a n)) atTop (𝓝 (price c K)) := by
  obtain ⟨⟨G,hG,hg,he⟩,_⟩ := ha.feasible.unshifted hc
  obtain ⟨g,_,hz,ht⟩ := ha.feasible.asymptotics hc
  have hh := tendsto_nhds_unique hz he
  subst g
  let v := Real.sqrt (2*(1+c)*G/(c*(2+c)))
  have hv := ha.feasible.prefix_limit hc hg
  have h₁ : K = (2+c)/2*v := tendsto_nhds_unique hk ht
  have h₂ : v^2 = 2*(1+c)*G/(c*(2+c)) := Real.sq_sqrt (by positivity)
  unfold law at hk
  have hu := ((((hk.pow 2).sub ((hv.const_mul 2).mul hk)).add
    (((hv.pow 2).const_mul (2+c)).div_const 2)).sub
    (hg.div_const 2)).div (hk.rpow_const (p := exponent c) (Or.inl hK.ne')) (Real.rpow_pos_of_pos hK _).ne'
  rw [← objective_value hc hK h₁ h₂]
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (value hc ha hn).symm

lemma knot_bound (hc : 0 < c) (ha : Relaxed c a) (hK : 0 < K) (hk : law c a K)
    (ht : 1 ≤ t) (m : ℕ) : mean c a m t ≤ price c K := by
  apply ge_of_tendsto (knot_limit hc ha hK hk)
  filter_upwards [eventually_ge_atTop m, (admissible_of_law hc ha hK hk).unbounded.eventually
    (eventually_ge_atTop t)] with n hn hn'
  exact (more c a (zero_lt_one.trans_le ht) hn).trans
    ((increasing hc ha n).monotoneOn ⟨ht,hn'⟩ ⟨ht.trans hn',le_rfl⟩ hn')

end Window

end FlatContainers.Yang
end
