import Gpt.FlatDomainRiseCap

/-!
For a finite vector satisfying the planar Yang inequalities at
its successive levels, the cumulants of the deviations from
the odd arithmetic progression admit a sign. The proof uses
only those inequalities and positivity of the first level.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n i j m : ℕ} {x z t : ℝ}

def polynomial (a : ℕ → ℝ) (n : ℕ) (z : ℝ) :=
  ∑ i ∈ Finset.range n, (z-a (i+1))*(z-3*a (i+1))

def Admissible (a : ℕ → ℝ) (m : ℕ) :=
  0 < a 1 ∧ ∀ n : ℕ, n ≤ m → polynomial a n (a (n+1)) ≤ 0

def rung (x : ℝ) (i : ℕ) : ℝ := (2*i+1)*x

def gap (a : ℕ → ℝ) (i : ℕ) : ℝ := rung (a 1) i - a (i+1)

def deficit (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, gap a i

def balance (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, deficit a (i+1)

def variance (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, gap a i ^ 2

def squareSum (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, a (i+1) ^ 2

lemma expand (a : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    polynomial a n z = n*z^2 - 4*z*total a n + 3*squareSum a n := by
  induction n with
  | zero => simp [polynomial,total,squareSum]
  | succ n ih =>
    unfold polynomial total squareSum at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    push_cast
    ring

lemma deficit_eq (a : ℕ → ℝ) (n : ℕ) :
    total a n = (n:ℝ)^2*a 1 - deficit a n := by
  induction n with
  | zero => simp [total,deficit]
  | succ n ih =>
    unfold total deficit at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,gap,rung]
    push_cast
    ring

lemma variance_eq (a : ℕ → ℝ) (n : ℕ) :
    3*squareSum a n =
      n*(4*(n:ℝ)^2-1)*(a 1)^2 -6*(2*n+1)*a 1*deficit a n +
      12*a 1*balance a n + 3*variance a n := by
  induction n with
  | zero => simp [squareSum,deficit,balance,variance]
  | succ n ih =>
    have hd : deficit a (n+1) = deficit a n + gap a n := Finset.sum_range_succ _ _
    have hb : balance a (n+1) = balance a n + deficit a (n+1) := Finset.sum_range_succ _ _
    have hv : variance a (n+1) = variance a n + gap a n ^ 2 := Finset.sum_range_succ _ _
    have hs : squareSum a (n+1) = squareSum a n + a (n+1)^2 := Finset.sum_range_succ _ _
    rw [hs,mul_add,ih,hb,hv,hd,gap,rung]
    push_cast
    ring

lemma increment (h : polynomial a n (a (n+1)) ≤ 0) :
    12*a 1*balance a n - (2*n+2)*a 1*deficit a n +
      n*gap a n ^ 2 - 4*gap a n*deficit a n + 3*variance a n ≤
      2*n*a 1*(deficit a n+gap a n) := by
  rw [expand,deficit_eq,variance_eq] at h
  rw [gap,rung]
  linarith only [h]

lemma algebra {b d e v p : ℝ} (hx : 0 < x) (hp : 1 ≤ p)
    (hb : 0 ≤ b) (hd : d ≤ b) (hl : 0 ≤ 4*d+x) (hv : 0 ≤ v)
    (hy : 12*x*b - (2*p+2)*x*d + p*e^2 - 4*e*d + 3*v ≤ 2*p*x*(d+e)) :
    0 ≤ b+(d+e) ∧ 0 ≤ 4*(d+e)+x := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  rcases le_total d 0 with h|h
  · have hh : 0 ≤ d+e := by
      apply nonneg_of_mul_nonneg_right _ (show 0 < 2*p*x by positivity)
      have hh : 0 ≤ d+x := by linarith only [hl,hx]
      linarith only [hy,mul_nonneg hx.le hb,hv,
        mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg e),sq_nonneg (e-2*d),
        mul_nonpos_of_nonpos_of_nonneg h hh,
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hp) hx.le) h]
    exact ⟨add_nonneg hb hh,by linarith only [hh,hx]⟩
  rcases le_total 0 e with he|he
  · exact ⟨add_nonneg hb (add_nonneg h he),by linarith only [h,he,hx]⟩
  have hd' := sub_nonneg.mpr hd
  have ha := mul_nonneg hx.le hd'
  have hc := mul_nonpos_of_nonpos_of_nonneg he h
  constructor
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 2*p*x by positivity)
    linarith only [hy,hv,hc,ha,mul_nonneg hp'.le ha,mul_nonneg hx.le hb,
      mul_nonneg hp'.le (sq_nonneg e)]
  · apply nonneg_of_mul_nonneg_right _ (mul_pos hp' hx)
    linarith only [hy,hv,hc,ha,mul_nonneg hx.le hb,mul_nonneg hp'.le (sq_nonneg (e+x))]

theorem invariant (ha : Admissible a m) (hn : n ≤ m+1) :
    0 ≤ balance a n ∧ deficit a n ≤ balance a n ∧ 0 ≤ 4*deficit a n+a 1 := by
  induction n with
  | zero => simpa [balance,deficit] using ha.1.le
  | succ n ih =>
    obtain ⟨hb,hd,hl⟩ := ih (by omega)
    have h₁ : balance a (n+1) = balance a n + deficit a (n+1) := Finset.sum_range_succ _ _
    have h₂ : deficit a (n+1) = deficit a n + gap a n := Finset.sum_range_succ _ _
    rw [h₁,h₂]
    by_cases h : n = 0
    · subst n
      simpa [gap,rung,balance,deficit] using ha.1.le
    have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hv : 0 ≤ variance a n := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh := algebra ha.1 hp hb hd hl hv (increment (ha.2 n (by omega)))
    exact ⟨hh.1,le_add_of_nonneg_left hb,hh.2⟩

theorem weighted (ha : Admissible a m) (hn : n ≤ m+1) :
    (∑ i ∈ Finset.range n, total a (i+1)) ≤
      ∑ i ∈ Finset.range n, ((i:ℝ)+1)^2*a 1 := by
  have h := (invariant ha hn).1
  unfold balance at h
  simp_rw [deficit_eq,Nat.cast_add,Nat.cast_one]
  rw [Finset.sum_sub_distrib]
  exact sub_le_self _ h

theorem partial_sum (ha : Admissible a m) (hn : n ≤ m+1) :
    total a n ≤ ((n:ℝ)^2+1/4)*a 1 := by
  rw [deficit_eq]
  linarith only [(invariant ha hn).2.2]

end FlatContainers.Riesz.Ladder
#print axioms FlatContainers.Riesz.Ladder.invariant
#print axioms FlatContainers.Riesz.Ladder.weighted
#print axioms FlatContainers.Riesz.Ladder.partial_sum
