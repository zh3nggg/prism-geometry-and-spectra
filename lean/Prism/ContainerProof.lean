import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Finite Dirichlet spectral vectors on flat manifolds and in Euclidean cubes

Scalar verification for the surface comparison. The ambient geometry, spectral
realization maps, Sobolev estimates, layer integrals, min-max principle and
Riesz mean inequality are analytic inputs, made explicit in the hypotheses.
The lattice count, arithmetic of the common cutoff, and passage from a bounded
energy comparison to equality of upper sets are proved below.

This file requires only Mathlib. Tested with Lean v4.37.1 and Mathlib at
58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.
-/

noncomputable section
namespace FlatContainers.Flat
open Real

variable {E Y M μ z m N q t g d : ℝ}

theorem fk :
    (let x : ℝ := 2.404^2/4
     0 < 1-x+x^2/4-x^3/36+x^4/576-x^5/14400)
    ∧ 18.15 < π*2.404^2 ∧ 9/(4*π^2) < 0.228 := by
  refine ⟨by norm_num, by linarith only [pi_gt_d4], ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < 4*π^2)).mpr
  nlinarith only [pi_gt_d4]

/-- The extra contribution of a complete vertical circle. -/
theorem full_cost {s : ℝ} (hs : 63/8 ≤ s^2) (hμ : 18 ≤ μ) :
    9/(4*s^2*μ) ≤ 0.016 := by
  have hh : 4*(63/8)*18 ≤ 4*s^2*μ := by gcongr
  apply (div_le_iff₀ (by linarith only [hh] : 0 < 4*s^2*μ)).mpr
  linarith only [hh]

theorem weighted (hμ : 0 < μ) (hμ' : μ ≤ E)
    (hM : 0 ≤ M) (hY : 0 ≤ Y) (hf : E*M ≤ 0.662*Y)
    (hg : g ≤ 0.228) (hd : d ≤ 0.016)
    (hi : Y ≤ μ*M+g*(μ+Y)+d*μ*(1+M)) :
    Y ≤ 2.46*μ ∧ M ≤ 1.63 ∧ 4*(g*Y+d*μ*M) ≤ 2.35*μ := by
  have h₁ := mul_le_mul_of_nonneg_right hμ' hM
  have h₂ := mul_le_mul_of_nonneg_right hg (add_nonneg hμ.le hY)
  have h₃ := mul_le_mul_of_nonneg_right hd (show 0 ≤ μ*(1+M) by positivity)
  have hy : Y ≤ 2.46*μ := by linarith only [h₁,h₂,h₃,hf,hi,hμ]
  refine ⟨hy,le_of_mul_le_mul_left ?_ hμ,?_⟩
  · linarith only [hy,hf,h₁,hμ]
  · have h₄ := mul_le_mul_of_nonneg_right hg hY
    have h₅ := mul_le_mul_of_nonneg_right hd (mul_nonneg hμ.le hM)
    linarith only [hy,h₄,h₅,hf,h₁,hμ]

theorem pointwise {b : ℝ} (hb : 0 ≤ b) :
    (1-(max (1-b) 0)^2)^2 ≤ 32*b/27 := by
  rcases le_total b 1 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hh : 0 ≤ b*(8-3*b)*(3*b-2)^2 :=
      mul_nonneg (mul_nonneg hb (by linarith)) (sq_nonneg _)
    linarith only [hh]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith only [h]

/-- Center the spectral interval at μ/2. All quantities are normalized by μ.
Here C is the centered term and L is the norm of the squared cutoff times u. -/
theorem centered {C L : ℝ} (hz : 0 < z) (hc : C ≤ (N+L)/2)
    (hd : 1-2*N+L^2 ≤ 32*M/(27*z))
    (hm : M ≤ 1.63) :
    C ≤ N+0.49/z := by
  have h : 32*M/(27*z) ≤ 1.96/z := by
    field_simp
    linarith only [hm]
  rw [show (1.96:ℝ)/z = 4*(0.49/z) by ring] at h
  linarith only [hc,hd,h,sq_nonneg (L-1)]

theorem rayleigh {C : ℝ} (hz : 0 < z) (hc : C ≤ N+0.49/z)
    (hq : q ≤ C + 2.35*(1+1/z)/z) :
    q ≤ N+(2.84+2.35/z)/z := by
  have h : N+0.49/z+2.35*(1+1/z)/z = N+(2.84+2.35/z)/z := by
    field_simp
    ring
  linarith only [hc,hq,h]

theorem cutoff (hz : 0 < z) (hm : m < 1) (hpay : 10/3 ≤ m*z)
    (hn : 1-3.26/z ≤ N) (hq : q ≤ N+(2.84+2.35/z)/z) :
    0 < N ∧ (1-m)*q/N ≤ 1-m/100 := by
  have hm0 : 0 < m := pos_of_mul_pos_left (by linarith only [hpay] : 0 < m*z) hz.le
  have h₀ : 10/3 < z := by linarith only [hpay,mul_lt_mul_of_pos_right hm hz]
  have hn0 : 0 < N := by
    linarith only [hn,(div_lt_iff₀ hz).mpr (show 3.26 < 1*z by linarith only [h₀])]
  have h₁ : 2.35/z ≤ 0.705*m := (div_le_iff₀ hz).mpr (by linarith only [hpay])
  have h₂ : (1-m)*(2.84+0.705*m)+0.99*3.26*m < 3.30 := by
    linarith only [hm0,sq_nonneg (m-0.775)]
  have h₃ : (1-m)*((2.84+2.35/z)/z) ≤ 0.99*m*(1-3.26/z) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hz).mpr
    rw [mul_assoc,sub_mul 1 (3.26/z) z,div_mul_cancel₀ _ hz.ne']
    linarith only [h₂,hpay,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hm.le)]
  refine ⟨hn0,(div_le_iff₀ hn0).mpr ?_⟩
  linarith only [h₃,mul_le_mul_of_nonneg_left hn (show 0 ≤ 0.99*m by positivity),
    mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hm.le)]
end FlatContainers.Flat

namespace FlatContainers.Slices
open Real

variable {E h μ z m : ℝ}

def arcs (E : ℝ) : ℕ := ⌈E/12⌉₊

theorem arc_bounds (hE : 18 ≤ E) :
    1 ≤ arcs E ∧ E ≤ 12*(arcs E : ℝ) ∧ (arcs E : ℝ) ≤ E/8 := by
  have ha : E/12 ≤ (arcs E : ℝ) := Nat.le_ceil _
  have hb : (arcs E : ℝ) < E/12+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨?_,by linarith only [ha],?_⟩
  · have hc : (1:ℝ) ≤ arcs E := by linarith
    exact_mod_cast hc
  by_cases hs : E ≤ 24
  · have hc : arcs E ≤ 2 := Nat.ceil_le.mpr (by push_cast; linarith)
    have hd : (arcs E : ℝ) ≤ 2 := by exact_mod_cast hc
    linarith only [hd,hE]
  · linarith only [hb,hs]

theorem sinh_bound : 22 < sinh (9/4)^2 := by
  have h₀ : (2.71828:ℝ) < exp 1 := by linarith only [exp_one_gt_d9]
  have h₁ : (9.487:ℝ) < exp (9/4) := by
    by_contra! h
    have hh := pow_le_pow_left₀ (exp_pos _).le h 4
    have hl := pow_lt_pow_left₀ h₀ (by norm_num) (by decide : (9:ℕ) ≠ 0)
    rw [← exp_natCast_mul] at hh hl
    norm_num at hh hl
    linarith only [hh,hl]
  have h₂ : (exp (9/4))⁻¹ < (0.1055:ℝ) := by
    rw [← one_div]
    exact (div_lt_iff₀ (exp_pos _)).mpr (by linarith only [h₁])
  rw [sinh_eq,exp_neg]
  have h₃ : (4.69075:ℝ) < (exp (9/4) - (exp (9/4))⁻¹)/2 := by linarith
  linarith only [pow_lt_pow_left₀ h₃ (by norm_num) (by decide : (2:ℕ) ≠ 0)]

def price (E : ℝ) : ℝ := 247*E/396

theorem price_lt (hE : 0 < E) : price E < 5*E/8 := by
  unfold price
  linarith only [hE]

theorem rescale (v E : ℝ) : v * price (v*E) = v^2 * price E := by
  unfold price
  ring

/-- The layer contribution is at most 494/99 per arc, strictly below 5. -/
theorem layers (hE : 18 ≤ E) {U W : ℝ}
    (hu : 0 ≤ U) (hu' : U ≤ 1+(10/3)/sinh (9/4)^2)
    (hw : W ≤ 2*(arcs E : ℝ)*(3/2+2/3))
    (hcs : h^2 ≤ U*W) : h^2 < price E := by
  have hp := (arc_bounds hE).2.2
  have hw' : W ≤ 13*E/24 := by linarith only [hw,hp]
  have hu'' : U < 38/33 := by
    have hh : (10/3)/sinh (9/4)^2 < (5:ℝ)/33 :=
      (div_lt_iff₀ (by linarith only [sinh_bound])).mpr (by linarith only [sinh_bound])
    linarith only [hh,hu']
  unfold price
  linarith only [hcs,mul_le_mul_of_nonneg_left hw' hu,
    mul_lt_mul_of_pos_right hu'' (show 0 < E by linarith)]

def NoCut (mass : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → mass t * sinh (3*t/2)^2 < 10/3

def LayerInput (E h : ℝ) (mass : ℝ → ℝ) : Prop :=
  NoCut mass → ∃ U W : ℝ, 0 ≤ U ∧ U ≤ 1+(10/3)/sinh (9/4)^2 ∧
    W ≤ 2*(arcs E : ℝ)*(3/2+2/3) ∧ h^2 ≤ U*W

theorem exists_cut (hE : 18 ≤ E) (hh : price E ≤ h^2)
    (mass : ℝ → ℝ) (hl : LayerInput E h mass) :
    ∃ t : ℝ, 0 < t ∧ 10/3 ≤ mass t*sinh (3*t/2)^2 := by
  by_contra! hf
  obtain ⟨U,W,hu,hu',hw,hcs⟩ := hl hf
  exact (layers hE hu hu' hw hcs).not_ge hh

/-- The data supplied by the two multiplier identities and min-max.
Here q, C and ν are divided by the input eigenvalue. -/
def PrefixTrial (E μ ν m z : ℝ) : Prop :=
  ∃ g d Y M C q N L : ℝ,
    0 ≤ M ∧ 0 ≤ Y ∧ E*M ≤ 0.662*Y ∧ g ≤ 0.228 ∧ d ≤ 0.016 ∧
    Y ≤ μ*M+g*(μ+Y)+d*μ*(1+M) ∧
    1-2*M/z ≤ N ∧ C ≤ (N+L)/2 ∧ 1-2*N+L^2 ≤ 32*M/(27*z) ∧
    μ*(q-C) ≤ (1+1/z)/z*(4*(g*Y+d*μ*M)) ∧ (0 < N → ν ≤ (1-m)*q/N)

theorem one_prefix (hμ : 0 < μ) (hμ' : μ ≤ E) (hm : m < 1)
    (hz : 0 < z) (hp : 10/3 ≤ m*z) {ν : ℝ}
    (ht : PrefixTrial E μ ν m z) : ν ≤ 1-m/100 := by
  obtain ⟨g,d,Y,M,C,q,N,L,hM,hY,hf,hg,hd,hi,hn,hc,hl,hq,hmin⟩ := ht
  obtain ⟨_,hma,hder⟩ := Flat.weighted hμ hμ' hM hY hf hg hd hi
  have hc' := Flat.centered hz hc hl hma
  have hq' : q ≤ C + 2.35*(1+1/z)/z := by
    have h₁ := mul_le_mul_of_nonneg_left hder
      (show 0 ≤ (1+1/z)/z by positivity)
    apply le_of_mul_le_mul_left _ hμ
    have heq : μ*(C + 2.35*(1+1/z)/z) = μ*C+(1+1/z)/z*(2.35*μ) := by ring
    rw [heq]
    linarith only [hq,h₁]
  have hn' : 1-3.26/z ≤ N := by
    linarith only [hn,div_le_div_of_nonneg_right
      (show 2*M ≤ 3.26 by linarith only [hma]) hz.le]
  obtain ⟨hpos,hcost⟩ := Flat.cutoff hz hm hp hn' (Flat.rayleigh hz hc' hq')
  exact (hmin hpos).trans hcost

theorem all_prefixes {ι : Type*} (mass : ℝ → ℝ) (v : ι → ℝ) (u : ℝ → ι → ℝ)
    (hv : ∀ i, 0 < v i ∧ v i ≤ E)
    (hE : 18 ≤ E) (hh : price E ≤ h^2) (hl : LayerInput E h mass)
    (hm : ∀ t, 0 < t → mass t < 1)
    (ht : ∀ t, 0 < t → 10/3 ≤ mass t*sinh (3*t/2)^2 →
      ∀ i, PrefixTrial E (v i) (u t i / v i) (mass t) (sinh (3*t/2)^2)) :
    ∃ t, 0 < t ∧ 0 < mass t ∧
      ∀ i, u t i ≤ (1-mass t/100)*v i := by
  obtain ⟨t,ht',hp⟩ := exists_cut hE hh mass hl
  have hs : 0 < sinh (3*t/2) := by
    rw [sinh_eq]
    exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by norm_num)
  have hz : 0 < sinh (3*t/2)^2 := by positivity
  have hmp : 0 < mass t := pos_of_mul_pos_left (by linarith only [hp] :
      0 < mass t*sinh (3*t/2)^2) hz.le
  refine ⟨t,ht',hmp,fun i => (div_le_iff₀ (hv i).1).mp ?_⟩
  exact one_prefix (hv i).1 (hv i).2 (hm t ht') hz hp (ht t ht' hp i)
end FlatContainers.Slices

namespace FlatContainers.Envelope
open Real Finset

/-- All positive lattice modes of squared radius at most 5j/2.
A generous finite bound on the coordinates makes the filter effective. -/
def modes (j : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (j+1)) ×ˢ (Icc 1 (j+1))).filter fun p => 2*(p.1^2+p.2^2) ≤ 5*j

theorem mem_modes {j a b : ℕ} :
    (a,b) ∈ modes j ↔ 1 ≤ a ∧ 1 ≤ b ∧ 2*(a^2+b^2) ≤ 5*j := by
  simp only [modes, mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1.1,h.1.2.1,h.2⟩
  rintro ⟨ha,hb,h⟩
  have hp : 5*j ≤ 2*(j+1)^2 := by nlinarith [Nat.le_mul_self j]
  refine ⟨⟨⟨ha,?_⟩,⟨hb,?_⟩⟩,h⟩
  · by_contra! hh
    nlinarith
  · by_contra! hh
    nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem small (j : ℕ) (hj : j ≤ 10) : j ≤ (modes j).card := by
  interval_cases j <;> decide

private theorem rectangle {j a b : ℕ} (hj : j ≤ a*b)
    (ht : 2*(a^2+b^2) ≤ 5*j) : j ≤ (modes j).card := by
  have hs : (Icc 1 a ×ˢ Icc 1 b) ⊆ modes j := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hy
    refine mem_modes.mpr ⟨h₁,h₃, le_trans ?_ ht⟩
    gcongr
  exact hj.trans (by simpa using card_le_card hs : a*b ≤ (modes j).card)

theorem square_count (j : ℕ) : j ≤ (modes j).card := by
  by_cases hj : j ≤ 10
  · exact small j hj
  let m := Nat.sqrt (j-1)
  have hm : 3 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have hlo : m^2+1 ≤ j := by
    have h : m^2 ≤ j-1 := Nat.sqrt_le' _
    omega
  have hhi : j ≤ (m+1)^2 := by
    have h : j-1 < (m+1)^2 := Nat.lt_succ_sqrt' _
    omega
  by_cases ht : j ≤ m*(m+1)
  · apply rectangle ht
    nlinarith [Nat.mul_le_mul_right (m-1) hm]
  · apply rectangle (show j ≤ (m+1)*(m+1) by simpa [sq] using hhi)
    nlinarith

/-- At b = λ_n, Riesz monotonicity and Cauchy--Schwarz imply the ratio used here.
All ordered eigenvalues are positive. -/
theorem ratio {a b j n : ℝ} (ha : 0 < a) (hj : 0 < j) (hn : j ≤ n)
    (hy : 3*a ≤ b → 4*j/(27*a) ≤ 4*n/(9*b)) :
    j*b ≤ 3*n*a := by
  by_cases h : 3*a ≤ b
  · have hh := (div_le_div_iff₀ (by positivity : 0 < 27*a)
      (by linarith only [ha,h] : 0 < 9*b)).mp (hy h)
    linarith only [hh]
  · linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hj.le,
      mul_le_mul_of_nonneg_right hn ha.le]

abbrev Profile := ℕ → ℝ

def Below (n : ℕ) (u v : Profile) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → u j ≤ v j

def Bounded (n : ℕ) (E : ℝ) (u : Profile) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → u j < E

def Upper (n : ℕ) (A : Set Profile) : Set Profile :=
  {v | ∃ u ∈ A, Below n u v}

theorem Below.trans {n : ℕ} {u v w : Profile}
    (huv : Below n u v) (hvw : Below n v w) : Below n u w :=
  fun i hi hi' => (huv i hi hi').trans (hvw i hi hi')

theorem square_scalar {j : ℕ} (hj : 1 ≤ j) :
    π^2*(5*(j:ℝ)/2) < 25*j := by
  have hp : π^2 < 10 := by nlinarith only [pi_lt_d2,pi_gt_d2]
  have h : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  linarith only [mul_lt_mul_of_pos_right hp h]

/-- Every planar scalar profile is dominated by a plane profile below 75n.
One may keep it unchanged or take the unit square. -/
theorem plane {A : Set Profile} {n : ℕ} {w : Profile} (hw : w ∈ A)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ (modes j).card →
      w j ≤ π^2*(5*j/2))
    (hm : ∀ v ∈ A, Monotone v)
    (hr : ∀ v ∈ A, ∀ j, 1 ≤ j → j ≤ n → (j:ℝ)*v n ≤ 3*n*v j) :
    ∀ v ∈ A, ∃ u ∈ A, Below n u v ∧ Bounded n (75*n) u := by
  have hu (j : ℕ) (hj : 1 ≤ j) : w j < 25*j :=
    (hs j hj (square_count j)).trans_lt (square_scalar hj)
  intro v hv
  by_cases h : Below n w v
  · refine ⟨w,hw,h,?_⟩
    intro i hi hin
    have hn' : (i:ℝ) ≤ n := by exact_mod_cast hin
    linarith only [hu i hi,hn',Nat.cast_nonneg (α := ℝ) n]
  · unfold Below at h
    push Not at h
    obtain ⟨j,hj,hjn,hjv⟩ := h
    have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    refine ⟨v,hv,fun _ _ _ => le_rfl,?_⟩
    intro i _ hin
    apply lt_of_le_of_lt (hm v hv hin)
    apply lt_of_mul_lt_mul_left _ hj'.le
    linarith only [hr v hv j hj hjn,mul_lt_mul_of_pos_left (hjv.trans (hu j hj)) hn]

/-- Reindexing by the ceiling j/d handles a trivial rank-d bundle. -/
theorem repeat_entries {A : Set Profile} {n k : ℕ} {E : ℝ} {f : ℕ → ℕ}
    (hf : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ f j ∧ f j ≤ n)
    (h : ∀ v ∈ A, ∃ u ∈ A, Below n u v ∧ Bounded n E u) :
    let A' := (fun u : Profile => u ∘ f) '' A
    ∀ v ∈ A', ∃ u ∈ A', Below k u v ∧ Bounded k E u := by
  intro A' v hv
  obtain ⟨w,hw,rfl⟩ := hv
  obtain ⟨u,hu,hl,hb⟩ := h w hw
  refine ⟨u ∘ f,⟨u,hu,rfl⟩,?_,?_⟩
  · exact fun j hj hj' => hl _ (hf j hj hj').1 (hf j hj hj').2
  · exact fun j hj hj' => hb _ (hf j hj hj').1 (hf j hj hj').2

/-- Plane A, surface B and square C. The surface map need only cover the
initial segment at or below E. Plane replacement supplies every higher entry. -/
theorem universal {A B C : Set Profile} {k : ℕ} {E : ℝ}
    (hA : ∀ v ∈ A, ∃ u ∈ A, Below k u v ∧ Bounded k E u)
    (hB : ∀ v ∈ B, ∃ w ∈ A, ∀ j, 1 ≤ j → j ≤ k → v j ≤ E → w j ≤ v j)
    (hC : ∀ v ∈ A, Bounded k E v → ∃ w ∈ C, Below k w v)
    (hs : C ⊆ B) (hp : C ⊆ A) :
    Upper k A = Upper k B ∧ Upper k B = Upper k C := by
  have hb : Upper k B ⊆ Upper k C := by
    rintro z ⟨v,hv,hz⟩
    obtain ⟨w,hw,hlo⟩ := hB v hv
    obtain ⟨u,hu,hw',he⟩ := hA w hw
    obtain ⟨x,hx,hx'⟩ := hC u hu he
    have huv : Below k u v := by
      intro j hj hj'
      rcases le_total (v j) E with h|h
      · exact (hw' _ hj hj').trans (hlo _ hj hj' h)
      · exact (he _ hj hj').le.trans h
    exact ⟨x,hx,hx'.trans (huv.trans hz)⟩
  refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm hb ?_⟩
  · rintro z ⟨v,hv,hz⟩
    obtain ⟨u,hu,huv,he⟩ := hA v hv
    obtain ⟨x,hx,hx'⟩ := hC u hu he
    exact ⟨x,hs hx,hx'.trans (huv.trans hz)⟩
  · intro z hz
    obtain ⟨x,hx,hz'⟩ := hb hz
    exact ⟨x,hp hx,hz'⟩
  · rintro z ⟨x,hx,hz⟩
    exact ⟨x,hs hx,hz⟩

/-- The ceiling of j/d for positive indices. -/
def index (d j : ℕ) := (j-1)/d+1

def repeated (d : ℕ) (A : Set Profile) : Set Profile :=
  (fun u : Profile => u ∘ index d) '' A

theorem index_bounds {d k j : ℕ} (h : j ≤ k) :
    1 ≤ index d j ∧ index d j ≤ index d k := by
  unfold index
  exact ⟨Nat.succ_pos _, Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1⟩

/-- Assuming the analytic comparison for the low initial segment, the
realization in the square, and the planar ratio inequality, no bound on
the target eigenvalues themselves is needed. A is the scalar plane,
B the surface, and C the open square, the latter two counting the bundle
rank. The assumptions hs and hp express the isometric chart embeddings. -/
theorem surface_comparison {A B C : Set Profile} {k d : ℕ} {w : Profile}
    (hw : w ∈ A)
    (hcount : ∀ j : ℕ, 1 ≤ j → j ≤ (modes j).card → w j ≤ π^2*(5*j/2))
    (hm : ∀ v ∈ A, Monotone v)
    (hr : ∀ v ∈ A, ∀ j, 1 ≤ j → j ≤ index d k →
      (j:ℝ)*v (index d k) ≤ 3*(index d k : ℝ)*v j)
    (hB : ∀ v ∈ B, ∃ u ∈ repeated d A,
      ∀ j, 1 ≤ j → j ≤ k → v j ≤ 75*(index d k : ℝ) → u j ≤ v j)
    (hC : ∀ v ∈ repeated d A, Bounded k (75*(index d k : ℝ)) v →
      ∃ u ∈ C, Below k u v)
    (hs : C ⊆ B) (hp : C ⊆ repeated d A) :
    Upper k (repeated d A) = Upper k B ∧ Upper k B = Upper k C := by
  have hA := plane hw hcount hm hr
  have hrep := repeat_entries (k := k) (f := index d)
    (fun _ _ h => index_bounds h) hA
  exact universal hrep hB hC hs hp
end FlatContainers.Envelope
end
