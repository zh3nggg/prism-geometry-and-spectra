import Gpt.FlatDomainWideHigh

/-!
Many common intervals at every order. The early cutoff in marks is
chosen to lie between 1.008 N and 1.01 N after integer rounding.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real Finset

variable {L : Ladder} {D : ℝ → ℝ} {ρ E x t s : ℝ} {k : ℕ}

open Ladder
variable {N : ℕ}

structure Trend (L : Ladder) : Prop where
  high : ∀ E : ℝ, 16000 ≤ E → E * √E / 16 ≤ L.loss E
  compare : ∀ E t : ℝ, 16000 ≤ E → 0 ≤ t → t ≤ E → L.loss t ≤ 12.35*t*(L.loss E/E)
  upper : ∀ E : ℝ, 16000 ≤ E → E/4-L.n E ≤ 113 * (L.loss E/E)

theorem Stock.growth (g : Stock L) (b : Control L D ρ) : Trend L := by
  have ho {E : ℝ} (he : 16000 ≤ E) := g.big_at (E:=E) (Or.inl he)
  have hl {E : ℝ} (he : 16000 ≤ E) : L.excess E ≤ L.loss E := by
    rw [excess_identity]
    exact le_add_of_nonneg_right (weyl_loss (ho he).pos.le).1
  constructor
  · intro E he
    exact (ho he).growth.trans (hl he)
  · intro E u he hu hu'
    exact ((ho he).compare b hu hu').trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hl he) (ho he).pos.le) (by positivity))
  · intro E he
    have hh := ho he
    have hu : D E/E ≤ 1.764*(L.loss E/E) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((hh.d_bound b).trans (mul_le_mul_of_nonneg_left (hl he) (by norm_num))) hh.pos.le
    have hp : 0 < L.loss E/E := div_pos (hh.gain.trans_le (hl he)) hh.pos
    linarith only [b.less E hh.pos,hu,hp]

theorem Trend.many (g : Trend L) (hn : 2^20 ≤ N) :
    ∃ B : Finset ℕ, (N:ℝ)/500 ≤ B.card ∧
      ∀ x ∈ B, 1008*N < 1000*x ∧ x ≤ 16*N ∧ L.Record x (L.loss (64*N)/(2048*N)) := by
  let R := L.loss (64*N)
  let d := R/(2048*N)
  let F (i : ℕ) := L.loss (4*i)-4*d*i
  have hn' : 1048576 ≤ (N:ℝ) := by exact_mod_cast (show 1048576 ≤ N from hn)
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hr : 16000 ≤ 64*(N:ℝ) := by linarith
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (g.high _ hr)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d*(2048*N) = R := div_mul_cancel₀ _ (by positivity)
  have hscale : R/(64*N) = 32*d := by
    apply (div_eq_iff (by positivity)).mpr
    linarith only [hd']
  have hcomp (i : ℕ) (hi : i ≤ 16*N) : L.loss (4*i) ≤ 12.35*(4*i)*(32*d) := by
    have ht : 4*(i:ℝ) ≤ 64*N := by
      have hh : (i:ℝ) ≤ 16*N := by exact_mod_cast hi
      linarith
    have hh := g.compare _ _ hr (by positivity) ht
    rw [← hscale]
    exact hh
  let K := 897*N/1000
  have h₀ (i : ℕ) (hi : i ≤ 16*N) (ht : 8*i ≤ 9*K) : F i ≤ 0.78*R := by
    have ht' : 100*(i:ℝ) ≤ 101*N := by exact_mod_cast (show 100*i ≤ 101*N by unfold K at ht; omega)
    unfold F
    linarith only [hcomp i hi,hd',mul_le_mul_of_nonneg_left ht' hd.le,hR]
  have h₁ (i : ℕ) (hi : i+1 ≤ 16*N) (ht : 9*K < 8*(i+1)) :
      F (i+1)-F i ≤ 180000*d := by
    have hr' : 16000 ≤ 4*(i:ℝ) := by exact_mod_cast (show 16000 ≤ 4*i by unfold K at ht; omega)
    have hh := g.upper _ hr'
    have hb : L.loss (4*i)/(4*i) ≤ 12.35*(32*d) := by
      apply (div_le_iff₀ (by linarith : 0 < 4*(i:ℝ))).mpr
      linarith only [hcomp i (by omega)]
    have hgap := g.high _ hr
    have hs : 1 ≤ √(64*(N:ℝ)) := by
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hd₀ : 1 ≤ 512*d := by
      apply le_of_mul_le_mul_left _ hn₀
      change 64*(N:ℝ)*√(64*(N:ℝ))/16 ≤ R at hgap
      linarith only [hd',hgap,mul_le_mul_of_nonneg_left hs hn₀.le]
    have hsec := L.secant (4*i) (4*(i+1:ℝ))
    unfold F loss
    push_cast
    linarith only [hd₀,hsec,hh,hb,hd]
  let B := marks F K (16*N)
  refine ⟨B,?_,?_⟩
  · have hb := marks_bound (b:=180000*d) (by positivity) h₀ h₁
    have hf : F (16*N) = R-4*d*(16*N) := by
      unfold F R
      push_cast
      rw [show 4*(16*(N:ℝ))=64*N by ring]
    rw [hf] at hb
    change R-4*d*(16*N) ≤ 0.78*R+180000*d*B.card at hb
    apply le_of_mul_le_mul_left _ hd
    linarith only [hb,hd',hR]
  · intro x hx
    obtain ⟨h,h',hm⟩ := mem_filter.mp hx
    have hp : 1008*N < 1000*x := by unfold K at h'; omega
    refine ⟨hp,Nat.le_of_lt_succ (mem_range.mp h),?_⟩
    intro j hj
    have hh := hm j hj
    unfold F at hh
    change 4*d*((x:ℝ)-j) ≤ _
    linarith only [hh]

theorem Trend.windows (g : Trend L) (hg : L.GlobalFirst) (hn : 2^20 ≤ N) :
    let a := √(N:ℝ)/512
    let r := ⌈a⌉₊
    ∃ B : Finset ℕ, (N:ℝ)/500 ≤ B.card ∧
      ∀ x ∈ B, N+3*r ≤ x ∧ x ≤ 16*N ∧
      ∀ j : ℕ, x-3*r ≤ j → j ≤ x-2*r →
        (4*((j:ℝ)+a) < L.z (j-1)) ∧
        ∀ y : ℝ, j ≤ y → y ≤ (j:ℝ)+a →
          ∀ s : ℝ, 0 ≤ s → L.moment s (4*y) < weyl.moment s (4*y) := by
  intro a r
  let d := L.loss (64*N)/(2048*N)
  have hn' : 1048576 ≤ (N:ℝ) := by exact_mod_cast (show 1048576 ≤ N from hn)
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hs : 1024 ≤ √(N:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have ha : 2 ≤ a := by unfold a; linarith
  have hr : a ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  have hl : 375*r ≤ N := by
    have hh : √(N:ℝ) ≤ (N:ℝ) := by
      nlinarith only [Real.sq_sqrt hn₀.le,hs]
    have hh' : 375*(r:ℝ) ≤ N := by unfold a at hr'; linarith
    exact_mod_cast hh'
  have hd : 8*a ≤ d := by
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

theorem blocks {L : Ladder} {N : ℕ} (g : Trend L) (hg : L.GlobalFirst) (hn : 2^20 ≤ N) :
    ∃ A : Finset ℕ, Blocks L N A ⌈√(N:ℝ)/512⌉₊ := by
  let r := ⌈√(N:ℝ)/512⌉₊
  obtain ⟨B,hB,h⟩ := g.windows hg hn
  obtain ⟨A,hA,hs,hh⟩ := pick B r
  have hb (x : ℕ) (hx : x ∈ A) : N + 3*r ≤ x ∧ x ≤ 16*N :=
    ⟨(h x (hA hx)).1,(h x (hA hx)).2.1⟩
  have hd : (A : Set ℕ).PairwiseDisjoint (run r) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun j hj hj' => ?_
    have h₁ := mem_Icc.mp hj
    have h₂ := mem_Icc.mp hj'
    have h₃ := hb _ hx
    have h₄ := hb _ hy
    rcases lt_or_gt_of_ne hxy with ht|ht
    · have := hs x hx y hy ht
      omega
    · have := hs y hy x hx ht
      omega
  have hw (x : ℕ) (hx : x ∈ A) : (run r x).card = r+1 := by
    have := hb _ hx
    rw [run,Nat.card_Icc]
    omega
  refine ⟨A,?_,hd,?_,?_,?_,?_⟩
  · have hh' : (A.biUnion (run r)).card = A.card*(r+1) := by
      rw [card_biUnion hd,sum_congr rfl hw,sum_const,smul_eq_mul]
    have hn' : B.card ≤ 2*(A.biUnion (run r)).card := by
      rw [hh']
      refine hh.trans ?_
      nlinarith
    have hn'' : (B.card:ℝ) ≤ 2*((A.biUnion (run r)).card:ℝ) := by exact_mod_cast hn'
    change (N:ℝ)/1000 ≤ ((A.biUnion (run r)).card:ℝ)
    linarith
  · intro x hx j hj
    have hi := mem_Icc.mp hj
    have := hb _ hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro x hx
    change √(N:ℝ)/512 ≤ (run r x).card
    rw [hw _ hx]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ r))
  · intro x hx j hj
    exact ((h x (hA hx)).2.2 _ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).1
  · intro x hx j hj
    exact ((h x (hA hx)).2.2 _ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2


end FlatContainers.Phase.Wide

