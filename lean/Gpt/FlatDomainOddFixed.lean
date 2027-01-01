import Gpt.FlatDomainOddMatrix
import Mathlib.Topology.Order.MonotoneConvergence

/-!
For a fixed infinite sequence the finite endpoint inequalities imply
all threshold inequalities by convex interpolation. Their normalized
Riesz means are monotone on the whole line.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder.Fixed
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n m : ℕ} {u t ε L : ℝ}

def Sequence (a : ℕ → ℝ) :=
  a 1 = 1 ∧ Monotone a ∧ Tendsto a atTop atTop ∧ ∀ n, Admissible a n

lemma of_coordinates (h : Class a) : Sequence a :=
  ⟨h.1,h.2.1,h.2.2.1,class_admissible h⟩

lemma threshold (h : Sequence a) (n : ℕ) (ht : t ≤ a (n+1)) :
    3*R₂ a n t ≤ 2*t*R₁ a n t := by
  induction n with
  | zero => simp [R₂,R₁]
  | succ n ih =>
    rcases le_or_gt t (a (n+1)) with ht'|ht'
    · have he : s a t n = 0 := max_eq_right (sub_nonpos.mpr ht')
      simpa [R₂,R₁,Finset.sum_range_succ,he] using ih ht'
    let l := a (n+1)
    let r := a (n+1+1)
    have h₀ : polynomial a (n+1) l ≤ 0 := by
      have hh := (h.2.2.2 n).2 n le_rfl
      simpa [polynomial,Finset.sum_range_succ,l] using hh
    have h₁ : polynomial a (n+1) r ≤ 0 := (h.2.2.2 (n+1)).2 _ le_rfl
    have he : (r-l)*polynomial a (n+1) t =
        (r-t)*polynomial a (n+1) l+(t-l)*polynomial a (n+1) r -
          (↑(n+1:ℕ):ℝ)*(r-l)*(r-t)*(t-l) := by
      rw [expand,expand,expand]
      ring
    have hl : 0 < t-l := sub_pos.mpr ht'
    have hr : 0 ≤ r-t := sub_nonneg.mpr ht
    have hb : 0 < r-l := by linarith only [hl,hr]
    have hh : polynomial a (n+1) t ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hb
      rw [he]
      exact sub_nonpos.mpr (le_trans
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr h₀)
          (mul_nonpos_of_nonneg_of_nonpos hl.le h₁)) (by positivity))
    have hg : polynomial a (n+1) t = 3*R₂ a (n+1) t - 2*t*R₁ a (n+1) t := by
      unfold polynomial R₂ R₁
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : a (i+1) ≤ t := (h.2.1 (Finset.mem_range.mp hi)).trans ht'.le
      rw [s,max_eq_left (sub_nonneg.mpr hi')]
      ring
    linarith only [hh,hg]

lemma exists_top (h : Sequence a) (t : ℝ) : ∃ n : ℕ, t ≤ a (n+1) := by
  obtain ⟨n,hn⟩ := (h.2.2.1.eventually (eventually_ge_atTop t)).exists
  exact ⟨n,le_trans hn (h.2.1 (Nat.le_succ n))⟩

def cut (h : Sequence a) (t : ℝ) := Nat.find (exists_top h t)
def mass (h : Sequence a) (t : ℝ) := R₂ a (cut h t) t
def rate (h : Sequence a) (t : ℝ) := mass h t/t^3

lemma reaches (h : Sequence a) (t : ℝ) : t ≤ a (cut h t+1) :=
  Nat.find_spec (exists_top h t)

lemma stable (h : Sequence a) (ht : t ≤ a (n+1)) : mass h t = R₂ a n t := by
  have hn : cut h t ≤ n := Nat.find_min' (exists_top h t) ht
  clear ht
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hh : t ≤ a (k+1) := (reaches h t).trans (h.2.1 (Nat.succ_le_succ hk))
    have he : s a t k = 0 := max_eq_right (sub_nonpos.mpr hh)
    rw [ih,R₂,R₂,Finset.sum_range_succ,he]
    simp

lemma normalized_all (h : Sequence a) (hu : 0 < u) (n : ℕ) :
    MonotoneOn (normalized a n) (Icc u (a (n+1))) := by
  have hz {x : ℝ} (hx : x ∈ Icc u (a (n+1))) := hu.trans_le hx.1
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (normalized_deriv a n (hz hx)).continuousAt.continuousWithinAt)
    (fun x hx => (normalized_deriv a n (hz (interior_subset hx))).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  rw [(normalized_deriv a n (hz hx')).deriv]
  exact div_nonneg (sub_nonneg.mpr (threshold h n hx'.2)) (by positivity)

lemma rate_zero (h : Sequence a) (ht : t ≤ 0) : rate h t = 0 := by
  have he : t ≤ a (0+1) := ht.trans (h.2.2.2 0).1.le
  rw [rate,stable h he]
  simp [R₂]

theorem monotone (h : Sequence a) : Monotone (rate h) := by
  intro u t hut
  rcases le_or_gt u 0 with hu|hu
  · rw [rate_zero h hu]
    rcases le_or_gt t 0 with ht|ht
    · exact (rate_zero h ht).ge
    unfold rate mass R₂
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have he := reaches h t
  rw [rate,rate,stable h (hut.trans he),stable h he]
  exact normalized_all h hu _ (left_mem_Icc.mpr (hut.trans he)) ⟨hut,he⟩ hut

lemma lower (h : Sequence a) (hl : Tendsto (rate h) atTop (𝓝 L)) :
    1 ≤ 6*L := by
  by_contra! hL
  have hh : 0 < 1-6*L := by linarith
  let t := 2+2/(1-6*L)
  have ht : 1 < t := by unfold t; linarith [div_pos (by norm_num : (0:ℝ) < 2) hh]
  have ht' : 0 < t := by linarith
  obtain ⟨n,hn⟩ := exists_nat_ge t
  let m := max n (cut h t)
  have he : t ≤ a (m+1) := (reaches h t).trans (h.2.1 (Nat.succ_le_succ (le_max_right _ _)))
  have hb : t ≤ rung 1 m := by
    have hm : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m from le_max_left _ _)
    unfold rung
    linarith only [ht,hn,hm]
  have hc := (cubic zero_lt_one ht'.le hb).2
  have hd := comparison (h.2.2.2 m) (t := t) (by rwa [h.1])
  rw [h.1] at hd
  have ha : rate h t ≤ L := ge_of_tendsto hl (by
    filter_upwards [eventually_ge_atTop t] with y hy using monotone h hy)
  rw [rate,stable h he,div_le_iff₀ (by positivity)] at ha
  have hp : 2 < t*(1-6*L) := by
    unfold t
    rw [add_mul,div_mul_cancel₀ _ hh.ne']
    linarith
  linarith only [hc,hd,ha,mul_lt_mul_of_pos_right hp (sq_pos_of_pos ht'),
    mul_pos ht' (sub_pos.mpr ht)]

end FlatContainers.Riesz.Ladder.Fixed
end


/-!
Second differences of a truncated square are bounded by twice
the squared step and equal this upper bound when already active.
Forward and backward differences at the nth level give the two
density inequalities independently of ties.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder.Fixed
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n m : ℕ} {u t ε L : ℝ}

def piece (u d : ℝ) :=
  max (u+2*d) 0 ^ 2 - 2*max (u+d) 0 ^ 2 + max u 0 ^ 2

lemma active (hu : 0 ≤ u) (hd : 0 ≤ t) : piece u t = 2*t^2 := by
  rw [piece,max_eq_left (by positivity),max_eq_left (by positivity),max_eq_left hu]
  ring

lemma bound (u : ℝ) (hd : 0 ≤ t) : 0 ≤ piece u t ∧ piece u t ≤ 2*t^2 := by
  rcases le_or_gt 0 u with h|h
  · rw [active h hd]
    exact ⟨by positivity,le_rfl⟩
  rw [piece,max_eq_right h.le]
  rcases le_or_gt 0 (u+t) with h'|h'
  · rw [max_eq_left (show 0 ≤ u+2*t by linarith),max_eq_left h']
    constructor
    · linarith only [sq_nonneg t,mul_nonneg (show 0 ≤ t-u by linarith) h']
    linarith only [sq_nonneg u]
  rw [max_eq_right h'.le]
  have hh : max (u+2*t) 0 ≤ t := max_le (by linarith) hd
  constructor
  · linarith only [sq_nonneg (max (u+2*t) 0)]
  linarith only [pow_le_pow_left₀ (le_max_right _ _) hh 2,sq_nonneg t]

lemma diff (a : ℕ → ℝ) (k : ℕ) (u d : ℝ) :
    R₂ a k (u+2*d)-2*R₂ a k (u+d)+R₂ a k u =
      ∑ i ∈ Finset.range k, piece (u-a (i+1)) d := by
  unfold R₂
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold s piece
  rw [show u+2*d-a (i+1)=u-a (i+1)+2*d by ring,show u+d-a (i+1)=u-a (i+1)+d by ring]

lemma forward (h : Sequence a) (n : ℕ) (hd : 0 ≤ t) :
    n*(2*t^2) ≤ mass h (a n+2*t)-2*mass h (a n+t)+mass h (a n) := by
  let k := max n (cut h (a n+2*t))
  have hk : n ≤ k := le_max_left _ _
  have ht : a n+2*t ≤ a (k+1) :=
    (reaches h _).trans (h.2.1 (Nat.succ_le_succ (le_max_right _ _)))
  rw [stable h ht,stable h (show a n+t ≤ a (k+1) by linarith),
    stable h (show a n ≤ a (k+1) by linarith),diff]
  have he : (∑ i ∈ Finset.range n, piece (a n-a (i+1)) t) = n*(2*t^2) := by
    rw [Finset.sum_congr rfl (g := fun _ => 2*t^2) (fun i hi =>
      active (sub_nonneg.mpr (h.2.1 (Finset.mem_range.mp hi))) hd)]
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => (bound _ hd).1)

lemma backward (h : Sequence a) (n : ℕ) (hd : 0 ≤ t) :
    mass h (a n)-2*mass h (a n-t)+mass h (a n-2*t) ≤ n*(2*t^2) := by
  have ht : a n ≤ a (n+1) := h.2.1 (Nat.le_succ _)
  have he := diff a n (a n-2*t) t
  rw [sub_add_cancel,show a n-2*t+t=a n-t by ring] at he
  rw [stable h ht,stable h (show a n-t ≤ a (n+1) by linarith),
    stable h (show a n-2*t ≤ a (n+1) by linarith),he]
  have hh := Finset.sum_le_sum (s := Finset.range n) (fun i _ => (bound (a n-2*t-a (i+1)) hd).2)
  rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh

def slice (h : Sequence a) (r : ℝ) (n : ℕ) := mass h (r*a n)/(a n)^3

lemma samples (h : Sequence a) (hl : Tendsto (rate h) atTop (𝓝 L)) (hu : 0 < u) :
    Tendsto (slice h u) atTop (𝓝 (L*u^3)) := by
  apply ((hl.comp (h.2.2.1.const_mul_atTop hu)).mul_const (u^3)).congr'
  filter_upwards [h.2.2.1.eventually (eventually_gt_atTop 0)] with n hn
  change mass h (u*a n)/(u*a n)^3*u^3 = mass h (u*a n)/(a n)^3
  field_simp

lemma above (h : Sequence a) (hn : 0 < a n) (he : 0 < ε) :
    2*ε^2*((n:ℝ)/a n) ≤ slice h (1+2*ε) n-2*slice h (1+ε) n+slice h 1 n := by
  have hh := forward h n (show 0 ≤ ε*a n by positivity)
  unfold slice
  rw [one_mul,show (1+2*ε)*a n=a n+2*(ε*a n) by ring,show (1+ε)*a n=a n+ε*a n by ring,
    ← mul_div_assoc 2 (mass h _) _,← sub_div,← add_div,le_div_iff₀ (by positivity)]
  have he' : 2*ε^2*((n:ℝ)/a n)*(a n)^3 = n*(2*(ε*a n)^2) := by field_simp
  exact he'.trans_le hh

lemma below (h : Sequence a) (hn : 0 < a n) (he : 0 < ε) :
    slice h 1 n-2*slice h (1-ε) n+slice h (1-2*ε) n ≤ 2*ε^2*((n:ℝ)/a n) := by
  have hh := backward h n (show 0 ≤ ε*a n by positivity)
  unfold slice
  rw [one_mul,show (1-2*ε)*a n=a n-2*(ε*a n) by ring,show (1-ε)*a n=a n-ε*a n by ring,
    ← mul_div_assoc 2 (mass h _) _,← sub_div,← add_div,div_le_iff₀ (by positivity)]
  have he' : 2*ε^2*((n:ℝ)/a n)*(a n)^3 = n*(2*(ε*a n)^2) := by field_simp
  exact hh.trans_eq he'.symm

end FlatContainers.Riesz.Ladder.Fixed
end


/-!
A fixed divergent numerical spectrum has a limiting slope. In the
unbounded case for the normalized mean its limiting slope is zero.
In the finite case the two density estimates determine it exactly.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder.Fixed
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n m : ℕ} {u t ε L : ℝ}

lemma density (h : Sequence a) (hl : Tendsto (rate h) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n:ℝ)/a n) atTop (𝓝 (3*L)) := by
  have hp : 0 < 3*L := by linarith only [lower h hl]
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro x hx
    obtain ⟨ε,he,he'⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/2)
      (div_pos (sub_pos.mpr hx) hp))
    obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he'
    have hε := (lt_div_iff₀ hp).mp he₂
    have hu := samples h hl (by linarith only [he₁] : 0 < 1-2*ε)
    have hv := samples h hl (by linarith only [he₁] : 0 < 1-ε)
    have hw := samples h hl (by norm_num : (0:ℝ)<1)
    have hq : 2*ε^2*x < L*1^3-2*(L*(1-ε)^3)+L*(1-2*ε)^3 := by
      linarith only [mul_lt_mul_of_pos_left hε (sq_pos_of_pos he)]
    filter_upwards [((hw.sub (hv.const_mul 2)).add hu).eventually (lt_mem_nhds hq),
      h.2.2.1.eventually (eventually_gt_atTop 0)] with n hn hn'
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hn (below h hn' he)) (by positivity)
  intro x hx
  obtain ⟨ε,he,he'⟩ := exists_between (div_pos (sub_pos.mpr hx) hp)
  have hε := (lt_div_iff₀ hp).mp he'
  have hu := samples h hl (show 0 < 1+2*ε by positivity)
  have hv := samples h hl (show 0 < 1+ε by positivity)
  have hw := samples h hl (by norm_num : (0:ℝ)<1)
  have hq : L*(1+2*ε)^3-2*(L*(1+ε)^3)+L*1^3 < 2*ε^2*x := by
    linarith only [mul_lt_mul_of_pos_left hε (sq_pos_of_pos he)]
  filter_upwards [((hu.sub (hv.const_mul 2)).add hw).eventually (gt_mem_nhds hq),
    h.2.2.1.eventually (eventually_gt_atTop 0)] with n hn hn'
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (above h hn' he) hn) (by positivity)

lemma crude (h : Sequence a) (hn : 0 < a n) : rate h (a n) ≤ n/a n := by
  rw [rate,stable h (h.2.1 (Nat.le_succ n))]
  have hh : R₂ a n (a n) ≤ ∑ _ ∈ Finset.range n, (a n)^2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    apply pow_le_pow_left₀ (s_nonneg _ _ _)
    have hi : 0 < a (i+1) := (h.2.2.2 0).1.trans_le (h.2.1 (Nat.succ_pos _))
    exact max_le (by linarith only [hi]) hn.le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  rw [div_le_div_iff₀ (by positivity) hn]
  linarith only [mul_le_mul_of_nonneg_right hh hn.le]

theorem limit (h : Sequence a) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 2 ∧ Tendsto (fun n => a n/(n:ℝ)) atTop (𝓝 r) := by
  rcases tendsto_atTop_of_monotone (monotone h) with hs|⟨b,hb⟩
  · have hh : Tendsto (fun n : ℕ => (n:ℝ)/a n) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hs.comp h.2.2.1)
      filter_upwards [h.2.2.1.eventually (eventually_gt_atTop 0)] with n hn using crude h hn
    refine ⟨0,le_rfl,by norm_num,?_⟩
    simpa only [Function.comp_def,inv_div] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hh
  have hp : 0 < 3*b := by linarith only [lower h hb]
  refine ⟨(3*b)⁻¹,by positivity,?_,?_⟩
  · rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [lower h hb]
  simpa only [inv_div] using (density h hb).inv₀ hp.ne'

end FlatContainers.Riesz.Ladder.Fixed
#print axioms FlatContainers.Riesz.Ladder.Fixed.limit
end


/-!
The infinite odd progression carries a tridiagonal matrix saturating
both identities. It realizes the largest slope for a single fixed
sequence, even in the smaller equality class.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder.Fixed
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n m : ℕ} {u t ε L : ℝ}

def odd (i : ℕ) : ℝ := 2*i+1
def edges (i : ℕ) := atom (i+1) (2*(i+1))

lemma up : PointsUp odd edges := by
  intro i j
  unfold edges atom odd
  split_ifs with h
  · subst j
    push_cast
    exact ⟨by positivity,by intro; linarith⟩
  simp

lemma pay (i : ℕ) : Balance odd edges i := by
  have he : (fun j => edges j i) = atom (i-1) (2*i) := by
    funext j
    by_cases h : i = 0
    · simp [edges,h,atom]
    by_cases h' : i=j+1
    · simp [edges,h',atom]
    simp [edges,atom,h',show j ≠ i-1 by omega]
  have hg := Moment.point odd i (i-1) (2*i)
  rw [← he] at hg
  have hf : Moment odd i (edges i) (2*(i+1)) ((odd (i+1)-odd i)*(2*(i+1))) :=
    Moment.point _ _ _ _
  refine Moment.restrict (hf.minus hg) (by ring) ?_
  by_cases h : i=0
  · norm_num [h,odd]
  unfold odd
  rw [Nat.cast_sub (by omega : 1 ≤ i)]
  push_cast
  ring

lemma example_exact : Class (actual odd) ∧ Exact (actual odd) := by
  have he := realize up pay
  refine ⟨⟨by norm_num [actual,odd],?_,?_,⟨he.choose⟩⟩,he⟩
  · intro i j hij
    unfold actual odd
    gcongr
  refine tendsto_atTop.2 fun y => ?_
  obtain ⟨k,hk⟩ := exists_nat_ge y
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  have hh : (k:ℝ) ≤ ↑(n-1 : ℕ) := by exact_mod_cast (show k ≤ n-1 by omega)
  unfold actual odd
  linarith only [hk,hh,Nat.cast_nonneg (α := ℝ) k]

lemma example_limit : Tendsto (fun n => actual odd n/(n:ℝ)) atTop (𝓝 2) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 2-(n:ℝ)⁻¹) atTop (𝓝 2) := by
    simpa only [sub_zero] using ht.const_sub 2
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold actual odd
  rw [Nat.cast_sub hn,Nat.cast_one]
  field_simp
  ring

def slopes (P : (ℕ → ℝ) → Prop) : Set ℝ :=
  {x | ∃ a : ℕ → ℝ, P a ∧ Tendsto (fun n => a n/(n:ℝ)) atTop (𝓝 x)}

lemma greatest {P : (ℕ → ℝ) → Prop} (hp : ∀ a, P a → Sequence a)
    (he : P (actual odd)) : IsGreatest (slopes P) 2 := by
  refine ⟨⟨_,he,example_limit⟩,?_⟩
  rintro x ⟨a,ha,hx⟩
  obtain ⟨r,_,hr,ht⟩ := limit (hp a ha)
  exact (tendsto_nhds_unique hx ht).trans_le hr

theorem order_of_limits :
    IsGreatest (slopes Sequence) 2 ∧
    IsGreatest (slopes Class) 2 ∧
    IsGreatest (slopes (fun a => Class a ∧ Exact a)) 2 ∧
    Tendsto (fun m => sSup (values m)/(m:ℝ)) atTop (𝓝 (9/4)) := by
  obtain ⟨hc,he⟩ := example_exact
  exact ⟨greatest (fun _ => id) (of_coordinates hc),
    greatest (fun _ => of_coordinates) hc,
    greatest (fun _ h => of_coordinates h.1) ⟨hc,he⟩,optimal_limit⟩

end FlatContainers.Riesz.Ladder.Fixed
#print axioms FlatContainers.Riesz.Ladder.Fixed.example_exact
#print axioms FlatContainers.Riesz.Ladder.Fixed.order_of_limits
end

