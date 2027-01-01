import Gpt.FlatDomainOddClip

/-!
Compare the exact odd sum with the cubic in the Weyl law.
The best asymptotic coefficient for the abstract terminal price
is 9/4. The clipped examples are numerical spectra, with no
geometrical realization assumed.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n i j m : ℕ} {x z t : ℝ}

lemma odd_expansion (x t : ℝ) (n : ℕ) :
    6*x*(∑ i ∈ Finset.range n, (t-rung x i)^2) =
      t^3 - (t-2*n*x)^3 - 2*n*x^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,rung]
    push_cast
    ring

lemma odd_identity (hx : 0 < x) (hl : n=0 ∨ (2*n-1)*x ≤ t)
    (hn : n ≤ m) (hr : n=m ∨ t ≤ rung x n) :
    6*x*R₂ (stair x) m t = t^3 - (t-2*n*x)^3 - 2*n*x^3 := by
  rw [truncate hx hn hr,← odd_expansion x t n]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [s,stair_apply,max_eq_left (sub_nonneg.mpr (lower_rung hx hl (Finset.mem_range.mp hi)))]

lemma error (hx : 0 < x) (hd : -x ≤ t) (ht : t ≤ x) :
    -x^3 ≤ t^3 ∧ t^3 ≤ x^2*t + x^3 := by
  have h : 0 ≤ t^2-t*x+x^2 := by
    linarith only [sq_nonneg (t-x),sq_nonneg t,sq_nonneg x]
  constructor
  · linarith only [mul_nonneg h (show 0 ≤ t+x by linarith only [hd])]
  rcases le_total t 0 with h₁|h₁
  · linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg x),
      mul_nonpos_of_nonpos_of_nonneg h₁ (sq_nonneg t)]
  · have hh := pow_le_pow_left₀ h₁ ht 2
    linarith only [mul_le_mul_of_nonneg_right hh h₁,pow_nonneg hx.le 3]

theorem cubic (hx : 0 < x) (ht : 0 ≤ t) (hm : t ≤ rung x m) :
    6*x*R₂ (stair x) m t ≤ t^3 ∧ t^3 ≤ 6*x*R₂ (stair x) m t + 2*x^2*t := by
  obtain ⟨n,hn,hl,hr⟩ := locate x t m
  have hr' : t ≤ rung x n := hr.elim (fun h => h.symm ▸ hm) id
  rw [odd_identity hx hl hn hr]
  by_cases h : n = 0
  · subst n
    have hh : t ≤ x := by simpa [rung] using hr'
    constructor <;> push_cast <;>
      linarith only [pow_nonneg ht 3,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hh 2) ht]
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₂ := hl.resolve_left h
  have hh : x ≤ t := by linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hx.le]
  unfold rung at hr'
  have he := error hx (show -x ≤ t-2*n*x by linarith only [h₂])
    (show t-2*n*x ≤ x by linarith only [hr'])
  constructor
  · linarith only [he.1,mul_le_mul_of_nonneg_right h₁ (pow_nonneg hx.le 3),pow_nonneg hx.le 3]
  · linarith only [he.2,mul_le_mul_of_nonneg_left hh (sq_nonneg x)]

theorem quadratic (ha : Admissible a m) (hz : 0 < a (m+1)) (hm : 1 ≤ m) :
    4*a (m+1)^2 ≤ 9*m*a 1*a (m+1) + 18*(a 1)^2 := by
  have h := (cubic ha.1 (by positivity) (covers ha hz hm)).2
  apply le_of_mul_le_mul_right _ hz
  linarith only [h,mul_le_mul_of_nonneg_left (terminal ha hz hm) ha.1.le]

theorem slope (ha : Admissible a m) (hz : 0 < a (m+1)) (hm : 1 ≤ m) :
    4*m*a (m+1) ≤ (9*(m:ℝ)^2+8)*a 1 := by
  rcases le_total (4*a (m+1)) (9*m*a 1) with h|h
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m),ha.1]
  apply le_of_mul_le_mul_right _ hz
  linarith only [mul_le_mul_of_nonneg_left (quadratic ha hz hm)
    (Nat.cast_nonneg (α := ℝ) m),mul_le_mul_of_nonneg_left h ha.1.le]

theorem witness (hx : 0 < x) (hm : 1 ≤ m) : Attainable x m (9*m*x/4) := by
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ := mul_le_mul_of_nonneg_right h₁ hx.le
  refine (characterization hx hm).mpr ⟨by linarith only [hx,h₂],?_⟩
  have h₃ : 2*(9*m*x/4)/3 ≤ rung x m := by
    unfold rung
    linarith only [hx,h₂]
  apply le_of_mul_le_mul_left _ hx
  linarith only [(cubic hx (by positivity) h₃).1]

def ratios (m : ℕ) := {r : ℝ | ∃ z, Attainable 1 m z ∧ r = z / m}

def best (m : ℕ) := sSup (ratios m)

theorem bounds (hm : 1 ≤ m) : 9/4 ≤ best m ∧ best m ≤ 9/4 + 2/(m:ℝ)^2 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hl : (9:ℝ)/4 ∈ ratios m := by
    refine ⟨_,witness zero_lt_one hm,?_⟩
    field_simp
  have hu : 9/4 + 2/(m:ℝ)^2 ∈ upperBounds (ratios m) := by
    rintro r ⟨z,⟨a,ha,ho,hx,hz⟩,rfl⟩
    have hh := slope ha (ha.1.trans_le (ho (by omega))) hm
    rw [hx,hz] at hh
    field_simp
    linarith only [hh]
  exact ⟨le_csSup ⟨_,hu⟩ hl,csSup_le ⟨_,hl⟩ hu⟩

theorem asymptotic : Tendsto best atTop (𝓝 (9/4)) := by
  have hh : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun m : ℕ => 9/4 + 2/(m:ℝ)^2) atTop (𝓝 (9/4)) := by
    simpa only [div_eq_mul_inv,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      ((hh.pow 2).const_mul 2).const_add ((9:ℝ)*4⁻¹)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_ge_atTop (1:ℕ)).mono fun _ hm => (bounds hm).1)
    ((eventually_ge_atTop (1:ℕ)).mono fun _ hm => (bounds hm).2)

end FlatContainers.Riesz.Ladder
#print axioms FlatContainers.Riesz.Ladder.cubic
#print axioms FlatContainers.Riesz.Ladder.quadratic
#print axioms FlatContainers.Riesz.Ladder.slope
#print axioms FlatContainers.Riesz.Ladder.witness
#print axioms FlatContainers.Riesz.Ladder.asymptotic
