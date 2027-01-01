import Gpt.FlatDomainOddPhysical

/-!
The active number of odd levels at the largest normalized endpoint
is exactly floor ((3m+2)/4), with a zero summand allowed. Solving
the resulting quadratic and using clipped lists certifies the exact
finite-rank optimum in the Yang relaxation.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n i j m : ℕ} {x z t : ℝ}

def count (m : ℕ) := (3*m+2)/4
def left (m : ℕ) : ℝ := 9*m/4
def right (m : ℕ) : ℝ := left m + 2/m
def lead (m : ℕ) : ℝ := 4*count m - (m:ℝ)
def center (m : ℕ) : ℝ := 6*(count m:ℝ)^2
def base (m : ℕ) : ℝ := 3*count m*(4*(count m:ℝ)^2-1)
def test (m : ℕ) (z : ℝ) := lead m*z^2 - 2*center m*z + base m
def disc (m : ℕ) := center m^2 - lead m*base m
def root (m : ℕ) := (center m + Real.sqrt (disc m))/lead m

lemma count_bounds (m : ℕ) : m ≤ 2*count m ∧ count m ≤ m ∧
    4*count m ≤ 3*m+2 ∧ 3*m ≤ 4*count m+1 := by unfold count; omega

lemma left_ge (hm : 1 ≤ m) : 1 ≤ left m := by
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold left
  linarith only [hh]

lemma left_le (m : ℕ) : left m ≤ right m :=
  le_add_of_nonneg_right (by positivity)

lemma span (hm : 1 ≤ m) (hl : left m ≤ z) (hu : z ≤ right m) :
    (2*count m-1)*1 ≤ 2*z/3 ∧ 2*z/3 ≤ rung 1 (count m) := by
  have h₁ : 4*(count m:ℝ) ≤ 3*m+2 := by exact_mod_cast (count_bounds m).2.2.1
  have h₂ : 3*(m:ℝ) ≤ 4*count m+1 := by exact_mod_cast (count_bounds m).2.2.2
  unfold right left at *
  constructor
  · linarith only [h₁,hl]
  unfold rung
  rcases le_or_gt m 2 with hh|hh
  · interval_cases m <;> norm_num [count] at hu ⊢ <;> linarith only [hu]
  have h₃ : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have h₄ : (2:ℝ)/m ≤ 2/3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h₃
  linarith only [hu,h₂,h₄]

lemma test_eq (hm : 1 ≤ m) (hl : left m ≤ z) (hu : z ≤ right m) :
    test m z = 9*R₂ (stair 1) m (2*z/3) - m*z^2 := by
  obtain ⟨hl',hu'⟩ := span hm hl hu
  have h := odd_identity zero_lt_one (Or.inr hl') (count_bounds m).2.1 (Or.inr hu')
  unfold test lead center base
  linarith only [h]

lemma interval (hm : 1 ≤ m) (hl : left m ≤ z) (hu : z ≤ right m) :
    Attainable 1 m z ↔ test m z ≤ 0 := by
  rw [characterization zero_lt_one hm,test_eq hm hl hu,sub_nonpos]
  exact and_iff_right ((left_ge hm).trans hl)

lemma left_ok (hm : 1 ≤ m) : Attainable 1 m (left m) := by
  simpa only [left,mul_one] using (witness zero_lt_one hm)

lemma right_bad (hm : 1 ≤ m) : ¬ Attainable 1 m (right m) := by
  rintro ⟨a,ha,ho,hx,hz⟩
  have h := quadratic ha (ha.1.trans_le (ho (by omega))) hm
  rw [hx,hz,right,left] at h
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp at h
  linarith only [h]

lemma lead_pos (hm : 1 ≤ m) : 0 < lead m := by
  have h : (m:ℝ) < 4*count m := by
    exact_mod_cast (show m < 4*count m by have := (count_bounds m).1; omega)
  exact sub_pos.mpr h

lemma increasing (hm : 1 ≤ m) (hl : left m ≤ z) : 0 ≤ lead m*z-center m := by
  have h₁ : (m:ℝ) ≤ 2*count m := by exact_mod_cast (count_bounds m).1
  have h₂ : (count m:ℝ) ≤ m := by exact_mod_cast (count_bounds m).2.1
  have h₃ := mul_le_mul_of_nonneg_left hl (lead_pos hm).le
  unfold lead left center at *
  linarith only [h₃,sq_nonneg (m:ℝ),
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

lemma completed (m : ℕ) (z : ℝ) :
    (lead m*z-center m)^2 = disc m + lead m*test m z := by
  unfold disc test
  ring

lemma discriminant (hm : 1 ≤ m) : 0 ≤ disc m := by
  have h := (interval hm le_rfl (left_le _)).mp (left_ok hm)
  linarith only [completed m (left m),sq_nonneg (lead m*left m-center m),
    mul_nonpos_of_nonneg_of_nonpos (lead_pos hm).le h]

lemma root_iff (hm : 1 ≤ m) (hl : left m ≤ z) : z ≤ root m ↔ test m z ≤ 0 := by
  rw [root,le_div_iff₀ (lead_pos hm)]
  have he := Real.sq_sqrt (discriminant hm)
  constructor
  · intro h
    have hh := pow_le_pow_left₀ (increasing hm hl)
      (show lead m*z-center m ≤ Real.sqrt (disc m) by linarith only [h]) 2
    exact nonpos_of_mul_nonpos_right
      (show lead m*test m z ≤ 0 by linarith only [hh,he,completed m z]) (lead_pos hm)
  · intro h
    have hh : lead m*z-center m ≤ Real.sqrt (disc m) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      linarith only [he,completed m z,mul_nonpos_of_nonneg_of_nonpos (lead_pos hm).le h]
    linarith only [hh]

lemma endpoints (hm : 1 ≤ m) : left m ≤ root m ∧ root m < right m := by
  refine ⟨(root_iff hm le_rfl).mpr ((interval hm le_rfl (left_le _)).mp (left_ok hm)),?_⟩
  by_contra! h
  exact right_bad hm ((interval hm (left_le _) le_rfl).mpr ((root_iff hm (left_le _)).mp h))

lemma upper_right (hm : 1 ≤ m) (h : Attainable 1 m z) : z ≤ right m := by
  obtain ⟨a,ha,ho,hx,hz⟩ := h
  have hh := slope ha (ha.1.trans_le (ho (by omega))) hm
  rw [hx,hz] at hh
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold right left
  field_simp
  linarith only [hh]

theorem maximum (hm : 1 ≤ m) : IsGreatest {z | Attainable 1 m z} (root m) := by
  obtain ⟨hl,hu⟩ := endpoints hm
  refine ⟨(interval hm hl hu.le).mpr ((root_iff hm hl).mp le_rfl),?_⟩
  intro z hz
  rcases le_total z (left m) with h|h
  · exact h.trans hl
  exact (root_iff hm h).mpr ((interval hm h (upper_right hm hz)).mp hz)

lemma homogeneous (hx : 0 < x) (m : ℕ) (z : ℝ) :
    R₂ (stair 1) m (2*(z/x)/3) = R₂ (stair x) m (2*z/3) / x^2 := by
  unfold R₂
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i _
  have he : 2*(z/x)/3 - stair 1 (i+1) = (2*z/3-stair x (i+1))/x := by
    rw [stair_apply,stair_apply,rung,rung]
    field_simp
  unfold s
  rw [he,← div_pow]
  rcases le_total 0 (2*z/3-stair x (i+1)) with hh|hh
  · rw [max_eq_left hh,max_eq_left (div_nonneg hh hx.le)]
  rw [max_eq_right hh,max_eq_right (div_nonpos_of_nonpos_of_nonneg hh hx.le),zero_div]

theorem upper (ha : Admissible a m) (hm : 1 ≤ m) : a (m+1) ≤ root m*a 1 := by
  rcases le_total (a (m+1)) (a 1) with h|h
  · exact h.trans (le_mul_of_one_le_left ha.1.le ((left_ge hm).trans (endpoints hm).1))
  apply (div_le_iff₀ ha.1).mp
  apply (maximum hm).2
  refine (characterization zero_lt_one hm).mpr ⟨(one_le_div ha.1).mpr h,?_⟩
  rw [homogeneous ha.1,div_pow,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (terminal ha (ha.1.trans_le h) hm) (sq_nonneg _)

end FlatContainers.Riesz.Ladder

namespace FlatContainers.Plane.Dirichlet.Odd
open Riesz Riesz.Ladder

theorem finite_ratio {U : Region} {m : ℕ} (hu : Body U) (hm : 1 ≤ m) :
    eigen U (m+1) ≤ Ladder.root m * eigen U 1 :=
  Ladder.upper (yang hu m) hm

end FlatContainers.Plane.Dirichlet.Odd
#print axioms FlatContainers.Riesz.Ladder.endpoints
#print axioms FlatContainers.Riesz.Ladder.maximum
#print axioms FlatContainers.Riesz.Ladder.upper
#print axioms FlatContainers.Plane.Dirichlet.Odd.finite_ratio
end


/-!
The parameters for an infinite extremal sequence with nonnegative
symmetric coordinate data. There is one last odd level, a possibly
empty block at 2z/3 and a block of m equal levels at z. Two edge
masses balance the first and second moments of the last odd level.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n i j m : ℕ} {x z t : ℝ}

structure Design (m : ℕ) where
  h : ℕ
  p : ℝ
  q : ℝ
  z : ℝ
  size : h < m
  top : 2 ≤ z
  rise : 2*h+1 < 2*z/3
  pos : 0 ≤ p
  aux : 0 ≤ q
  sum : p+q = 2*(h+1)
  cost : p*(2*z/3-(2*h+1))+q*(z-(2*h+1)) = 4*(h+1)
  mid : p*(z-(2*h+1)) = 2*(m-(h:ℝ)-1)*z

lemma root_zero (hm : 1 ≤ m) : test m (root m) = 0 := by
  have hp : lead m*root m-center m = Real.sqrt (disc m) := by
    unfold root
    rw [mul_div_cancel₀ _ (lead_pos hm).ne']
    ring
  have h := completed m (root m)
  rw [hp,Real.sq_sqrt (discriminant hm)] at h
  exact (mul_eq_zero.mp (show lead m*test m (root m) = 0 by linarith only [h])).resolve_left
    (lead_pos hm).ne'

lemma strict_left (hm : 1 ≤ m) : left m < root m := by
  obtain ⟨hl,_⟩ := endpoints hm
  obtain ⟨hb,ht⟩ := span hm le_rfl (left_le _)
  have hc : (1:ℝ) ≤ count m := by
    exact_mod_cast (show 1 ≤ count m by have := (count_bounds m).1; omega)
  have he := odd_identity zero_lt_one (Or.inr hb) (count_bounds m).2.1 (Or.inr ht)
  have hd : -1 ≤ 2*left m/3-2*count m*1 := by linarith only [hb]
  have hs : (2*left m/3-2*count m*1) ≤ 1 := by unfold rung at ht; linarith only [ht]
  have hj : test m (left m) < 0 := by
    have hh := (error zero_lt_one hd hs).1
    rw [test_eq hm le_rfl (left_le _)]
    unfold left at *
    linarith only [he,hh,hc]
  apply lt_of_le_of_ne hl
  intro eq
  have hh := root_zero hm
  rw [← eq] at hh
  exact hj.ne hh

theorem design (hm : 1 ≤ m) : ∃ D : Design m, D.z = root m := by
  let k := count m
  let z := root m
  have hk : 1 ≤ k := by unfold k; have := (count_bounds m).1; omega
  have hk' : k ≤ m := (count_bounds m).2.1
  have h₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (k:ℝ) ≤ m := by exact_mod_cast hk'
  have h₂ : 4*(k:ℝ) ≤ 3*m+2 := by exact_mod_cast (count_bounds m).2.2.1
  have hl : 9*(m:ℝ)/4 < z := strict_left hm
  have hz : 2 ≤ z := by linarith only [h₀,hl]
  have hb : 2*(k:ℝ)-1 < 2*z/3 := by linarith only [h₂,hl]
  have ht := (span hm (endpoints hm).1 (endpoints hm).2.le).2
  have ht' : 2*z/3 ≤ 2*(k:ℝ)+1 := by simpa [rung] using ht
  have hp : 0 < z-(2*(k:ℝ)-1) := by linarith only [hz,hb]
  let p := 2*((m:ℝ)-k)*z/(z-(2*(k:ℝ)-1))
  let q := 2*(k:ℝ)-p
  have hs : p*(z-(2*(k:ℝ)-1)) = 2*((m:ℝ)-k)*z := div_mul_cancel₀ _ hp.ne'
  have he : (4*(k:ℝ)-m)*z^2 - 2*(6*(k:ℝ)^2)*z + 3*k*(4*(k:ℝ)^2-1) = 0 :=
    root_zero hm
  have hc : p*(2*z/3-(2*(k:ℝ)-1))+q*(z-(2*(k:ℝ)-1)) = 4*k := by
    apply mul_right_cancel₀ hp.ne'
    unfold q
    linarith only [he,congrArg (fun t => t*z) hs]
  have hp' : 0 ≤ p :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h₁)) (by linarith only [hz])) hp.le
  have hq : 0 ≤ q := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < z by linarith only [hz])
    have ha : p+q = 2*(k:ℝ) := by unfold q; ring
    linarith only [hc,congrArg (fun t => t*(2*z/3-(2*(k:ℝ)-1))) ha,
      mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) k)]
  have hh : ((k-1:ℕ):ℝ) = k-1 := Nat.cast_sub hk |>.trans (by norm_num)
  refine ⟨⟨k-1,p,q,z,by omega,hz,?_,hp',hq,?_,?_,?_⟩,rfl⟩
  · rw [hh]
    linarith only [hb]
  · rw [hh]
    unfold q
    ring
  · rw [hh]
    linarith only [hc]
  · rw [hh]
    linarith only [hs]

end FlatContainers.Riesz.Ladder
#print axioms FlatContainers.Riesz.Ladder.design
end

