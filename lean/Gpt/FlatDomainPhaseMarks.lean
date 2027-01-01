import Gpt.FlatDomainPhaseRecord

/-!
Many records without differentiation or logarithms. A linear penalty on
the integer grid leaves a fixed portion of the terminal value unaccounted
for by early records. An upper increment bound controls each later record.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset

def marks (F : ℕ → ℝ) (N t : ℕ) :=
  (range (t+1)).filter (fun i => 9*N < 8*i ∧ ∀ j ≤ i, F j ≤ F i)

lemma marks_mono (F : ℕ → ℝ) (N : ℕ) {u v : ℕ} (h : u ≤ v) :
    marks F N u ⊆ marks F N v :=
  filter_subset_filter _ (range_mono (Nat.succ_le_succ h))

lemma marks_bound {F : ℕ → ℝ} {a b : ℝ} {N t : ℕ} (hb : 0 ≤ b)
    (h₀ : ∀ i ≤ t, 8*i ≤ 9*N → F i ≤ a)
    (h₁ : ∀ i, i+1 ≤ t → 9*N < 8*(i+1) → F (i+1)-F i ≤ b) :
    F t ≤ a + b * (marks F N t).card := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have prev (j) (hj : j < t) : F j ≤ a + b * (marks F N j).card :=
      ih _ hj (fun i hi => h₀ i (hi.trans hj.le)) (fun i hi => h₁ i (hi.trans hj.le))
    by_cases h : 8*t ≤ 9*N
    · exact (h₀ _ le_rfl h).trans (le_add_of_nonneg_right (by positivity))
    by_cases hm : ∀ j ≤ t, F j ≤ F t
    · cases t with
      | zero => omega
      | succ i =>
        have ht : i+1 ∈ marks F N (i+1) :=
          mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hm⟩
        have hn : i+1 ∉ marks F N i := fun hi =>
          (lt_irrefl _) (mem_range.mp (mem_filter.mp hi).1)
        have hc : ((marks F N i).card:ℝ)+1 ≤ (marks F N (i+1)).card := by
          exact_mod_cast Nat.succ_le_of_lt (card_lt_card
            (ssubset_iff_of_subset (marks_mono F N (Nat.le_succ i)) |>.mpr ⟨_,ht,hn⟩))
        linarith only [prev i (by omega),h₁ i le_rfl (by omega),mul_le_mul_of_nonneg_left hc hb]
    push Not at hm
    obtain ⟨j,hj,hf⟩ := hm
    have hj' : j < t := lt_of_le_of_ne hj (by rintro rfl; exact (lt_irrefl _ hf))
    refine hf.le.trans ((prev j hj').trans (add_le_add_right ?_ _))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (marks_mono F N hj))) hb

namespace Ladder
variable {L : Ladder} {N : ℕ}

/-- Only three estimates on the signed deficit are used in finding the records. -/
structure Growth (L : Ladder) : Prop where
  high : ∀ E : ℝ, 8000 ≤ E → E * √E / 16 ≤ L.loss E
  compare : ∀ E t : ℝ, 8000 ≤ E → 0 ≤ t → t ≤ E → L.loss t ≤ 11.2*t*(L.loss E/E)
  upper : ∀ E : ℝ, 8000 ≤ E → E/4-L.n E ≤ 103 * (L.loss E/E)

theorem Growth.many (g : Growth L) (hn : 2^20 ≤ N) :
    ∃ B : Finset ℕ, (N:ℝ)/500 ≤ B.card ∧
      ∀ x ∈ B, 9*N < 8*x ∧ x ≤ 16*N ∧ L.Record x (L.loss (64*N)/(1024*N)) := by
  let R := L.loss (64*N)
  let d := R/(1024*N)
  let F (i : ℕ) := L.loss (4*i)-4*d*i
  have hn' : 1048576 ≤ (N:ℝ) := by exact_mod_cast (show 1048576 ≤ N from hn)
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hr : 8000 ≤ 64*(N:ℝ) := by linarith
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (g.high _ hr)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d*(1024*N) = R := div_mul_cancel₀ _ (by positivity)
  have hscale : R/(64*N) = 16*d := by
    apply (div_eq_iff (by positivity)).mpr
    linarith only [hd']
  have hcomp (i : ℕ) (hi : i ≤ 16*N) : L.loss (4*i) ≤ 11.2*(4*i)*(16*d) := by
    have ht : 4*(i:ℝ) ≤ 64*N := by
      have hh : (i:ℝ) ≤ 16*N := by exact_mod_cast hi
      linarith
    have hh := g.compare _ _ hr (by positivity) ht
    rw [← hscale]
    exact hh
  have h₀ (i : ℕ) (hi : i ≤ 16*N) (ht : 8*i ≤ 9*N) : F i ≤ 0.79*R := by
    have ht' : 8*(i:ℝ) ≤ 9*N := by exact_mod_cast ht
    unfold F
    linarith only [hcomp i hi,hd',mul_le_mul_of_nonneg_left ht' hd.le,hR]
  have h₁ (i : ℕ) (hi : i+1 ≤ 16*N) (ht : 9*N < 8*(i+1)) :
      F (i+1)-F i ≤ 75000*d := by
    have hr' : 8000 ≤ 4*(i:ℝ) := by exact_mod_cast (show 8000 ≤ 4*i by omega)
    have hh := g.upper _ hr'
    have hb : L.loss (4*i)/(4*i) ≤ 11.2*(16*d) := by
      apply (div_le_iff₀ (by linarith : 0 < 4*(i:ℝ))).mpr
      linarith only [hcomp i (by omega)]
    have hgap := g.high _ hr
    have hs : 1 ≤ √(64*(N:ℝ)) := by
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hd₀ : 1 ≤ 256*d := by
      apply le_of_mul_le_mul_left _ hn₀
      change 64*(N:ℝ)*√(64*(N:ℝ))/16 ≤ R at hgap
      linarith only [hd',hgap,mul_le_mul_of_nonneg_left hs hn₀.le]
    have hsec := L.secant (4*i) (4*(i+1:ℝ))
    unfold F loss
    push_cast
    linarith only [hd₀,hsec,hh,hb,hd]
  let B := marks F N (16*N)
  refine ⟨B,?_,?_⟩
  · have hb := marks_bound (b:=75000*d) (by positivity) h₀ h₁
    have hf : F (16*N) = R-4*d*(16*N) := by
      unfold F R
      push_cast
      rw [show 4*(16*(N:ℝ))=64*N by ring]
    rw [hf] at hb
    change R-4*d*(16*N) ≤ 0.79*R+75000*d*B.card at hb
    apply le_of_mul_le_mul_left _ hd
    linarith only [hb,hd',hR]
  · intro x hx
    obtain ⟨h,h',hm⟩ := mem_filter.mp hx
    refine ⟨h',Nat.le_of_lt_succ (mem_range.mp h),?_⟩
    intro j hj
    have hh := hm j hj
    unfold F at hh
    change 4*d*((x:ℝ)-j) ≤ _
    linarith only [hh]

theorem Growth.windows (g : Growth L) (hg : L.GlobalFirst) (hn : 2^20 ≤ N) :
    let a := √(N:ℝ)/512
    let r := ⌈a⌉₊
    ∃ B : Finset ℕ, (N:ℝ)/500 ≤ B.card ∧
      ∀ x ∈ B, N+3*r ≤ x ∧ x ≤ 16*N ∧
      ∀ j : ℕ, x-3*r ≤ j → j ≤ x-2*r →
        (4*((j:ℝ)+a) < L.z (j-1)) ∧
        ∀ y : ℝ, j ≤ y → y ≤ (j:ℝ)+a →
          ∀ s : ℝ, 0 ≤ s → L.moment s (4*y) < weyl.moment s (4*y) := by
  intro a r
  let d := L.loss (64*N)/(1024*N)
  have hn' : 1048576 ≤ (N:ℝ) := by exact_mod_cast (show 1048576 ≤ N from hn)
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hs : 1024 ≤ √(N:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have ha : 2 ≤ a := by unfold a; linarith
  have hr : a ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  have hl : 24*r ≤ N := by
    have hh : √(N:ℝ) ≤ (N:ℝ) := by
      nlinarith only [Real.sq_sqrt hn₀.le,hs]
    have hh' : 24*(r:ℝ) ≤ N := by unfold a at hr'; linarith
    exact_mod_cast hh'
  have hd : 16*a ≤ d := by
    unfold a d
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := g.high (64*N) (by linarith)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64),
      show √(64:ℝ) = 8 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num] at hh
    linarith
  have hd' : 6 ≤ d := by linarith
  obtain ⟨B,hB,h⟩ := g.many hn
  refine ⟨B,hB,?_⟩
  intro x hx
  obtain ⟨hh,hx',hrec⟩ := h x hx
  have hj : N+3*r ≤ x := by omega
  refine ⟨hj,hx',?_⟩
  intro j hj₁ hj₂
  have hj₀ : 1 ≤ j := by omega
  have hx₀ : 3*(r:ℝ)+(j:ℝ) ≥ x := by exact_mod_cast (show 3*r+j ≥ x by omega)
  have hx₁ : 2*(r:ℝ)+(j:ℝ) ≤ x := by exact_mod_cast (show 2*r+j ≤ x by omega)
  have he : L.Record x d := hrec
  constructor
  · apply L.n_le.mp
    have hp : (L.n (4*((j:ℝ)+a)):ℝ) < j := by
      have hrn : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith)
      have hn₁ : j+r < x := by omega
      have hn₂ : (j:ℝ)+r < x := by exact_mod_cast hn₁
      have hn₃ : (L.n (4*((j:ℝ)+a)):ℝ) ≤ L.n (4*((j:ℝ)+r)) :=
        Nat.cast_le.mpr (L.n_mono (by linarith))
      have ht := he (j+r) hn₁.le
      unfold loss at ht
      push_cast at ht
      have hm₁ : ((x:ℝ)+(j+r))/2-d < j := by linarith
      have hp₁ : 0 < 4*(x:ℝ)-4*(j+r) := by linarith
      have ht' : (L.n (4*((j:ℝ)+r)):ℝ) < j := by
        apply (mul_lt_mul_iff_left₀ hp₁).mp
        linarith only [ht,L.secant (4*((j:ℝ)+r)) (4*x),mul_lt_mul_of_pos_right hm₁ hp₁]
      exact hn₃.trans_lt ht'
    have hp' : L.n (4*((j:ℝ)+a)) < j := by exact_mod_cast hp
    omega
  · intro y hy hy' s hs'
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj₀
    exact he.all_orders hg hd' (by linarith) (by linarith) (by linarith) hs'

end Ladder
end FlatContainers.Phase

