import Gpt.FlatDomainOddTangent

/-!
The endpoint criterion is also sufficient in the relaxation
consisting of a nondecreasing list with Yang inequalities at
all its levels. A clipped arithmetic progression realizes every
permitted endpoint.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n i j m : ℕ} {x z t : ℝ}

def Attainable (x : ℝ) (m : ℕ) (z : ℝ) :=
  ∃ a : ℕ → ℝ, Admissible a m ∧ Monotone a ∧ a 1 = x ∧ a (m+1) = z

def stop (x b : ℝ) (m : ℕ) (z : ℝ) (i : ℕ) :=
  if i ≤ m then min (stair x i) b else z

lemma stop_mono {b : ℝ} (hx : 0 < x) (hb : b ≤ z) (m : ℕ) :
    Monotone (stop x b m z) := by
  intro i j h
  by_cases hj : j ≤ m
  · rw [stop,stop,ite_eq_left hj,ite_eq_left (h.trans hj)]
    exact min_le_min (rung_mono hx (Nat.sub_le_sub_right h 1)) le_rfl
  by_cases hi : i ≤ m
  · rw [stop,stop,ite_eq_left hi,ite_eq_right hj]
    exact (min_le_right _ _).trans hb
  rw [stop,stop,ite_eq_right hi,ite_eq_right hj]

lemma stair_polynomial (x t : ℝ) (n : ℕ) :
    polynomial (stair x) n t = n*(t-(2*n-1)*x)*(t-rung x n) := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    unfold polynomial at *
    rw [Finset.sum_range_succ,ih,stair_apply]
    unfold rung
    push_cast
    ring

lemma stop_early {b : ℝ} (hx : 0 < x) (z : ℝ) (hn : n < m) :
    polynomial (stop x b m z) n (stop x b m z (n+1)) ≤ 0 := by
  let t := min (rung x n) b
  have he : stop x b m z (n+1) = t := by rw [stop,ite_eq_left (show n+1 ≤ m from hn)]; rfl
  have hi (i : ℕ) (h : i < n) :
      stop x b m z (i+1) = min (rung x i) t := by
    rw [stop,ite_eq_left (show i+1 ≤ m by omega),stair_apply]
    unfold t
    rw [← min_assoc,min_eq_left (rung_mono hx h.le)]
  obtain ⟨k,hk,hl,hr⟩ := locate x t n
  have hr' : t ≤ rung x k := hr.elim (fun h => h.symm ▸ (min_le_left _ _)) id
  have hh : polynomial (stair x) k t = polynomial (stop x b m z) n t := by
    unfold polynomial
    refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono hk) ?_)
    · refine Finset.sum_congr rfl ?_
      intro i h
      have h' := Finset.mem_range.mp h
      rw [hi i (h'.trans_le hk),min_eq_left (lower_rung hx hl h'),stair_apply]
    · intro i h h'
      have hk' : k ≤ i := Nat.le_of_not_gt (mt Finset.mem_range.mpr h')
      rw [hi i (Finset.mem_range.mp h),min_eq_right (hr'.trans (rung_mono hx hk'))]
      simp
  rw [he,← hh,stair_polynomial]
  rcases hl with rfl|hl
  · simp
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hl)) (sub_nonpos.mpr hr')

lemma stop_terminal (x z : ℝ) (m : ℕ) :
    shifted (stop x (2*z/3) m z) m z = R₂ (stair x) m (2*z/3) := by
  refine Finset.sum_congr rfl ?_
  intro i h
  rw [stop,ite_eq_left (show i+1 ≤ m from Finset.mem_range.mp h),s]
  rcases le_total (stair x (i+1)) (2*z/3) with hh|hh
  · rw [min_eq_left hh,max_eq_left (sub_nonneg.mpr hh)]
  rw [min_eq_right hh,max_eq_right (sub_nonpos.mpr hh),sub_self]

theorem characterization (hx : 0 < x) (hm : 1 ≤ m) :
    Attainable x m z ↔ x ≤ z ∧ 9*R₂ (stair x) m (2*z/3) ≤ m*z^2 := by
  constructor
  · rintro ⟨a,ha,ho,rfl,rfl⟩
    have hh := ho (Nat.le_add_left 1 m)
    exact ⟨hh,terminal ha (hx.trans_le hh) hm⟩
  rintro ⟨hz,ht⟩
  rcases le_total x (2*z/3) with h|h
  · let a := stop x (2*z/3) m z
    have h₁ : a 1 = x := by
      unfold a
      rw [stop,ite_eq_left hm]
      simpa [stair,rung] using min_eq_left h
    have h₂ : a (m+1) = z := by simp [a,stop]
    refine ⟨a,⟨h₁.symm ▸ hx,?_⟩,stop_mono hx (by linarith only [hx,hz]) m,h₁,h₂⟩
    intro n hn
    rcases hn.eq_or_lt with he|hn
    · subst n
      have hp := completion a m z
      have hc : shifted a m z = R₂ (stair x) m (2*z/3) := stop_terminal x z m
      rw [h₂]
      linarith only [hp,hc,ht]
    exact stop_early hx z hn
  · let a := stop x x m z
    have h₀ (i : ℕ) (hi : i < m) : a (i+1) = x := by
      unfold a
      rw [stop,ite_eq_left (show i+1 ≤ m from hi),stair_apply,min_eq_right]
      unfold rung
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hx.le]
    have h₁ := h₀ 0 hm
    have h₂ : a (m+1) = z := by simp [a,stop]
    refine ⟨a,⟨h₁.symm ▸ hx,?_⟩,stop_mono hx hz m,h₁,h₂⟩
    intro n hn
    rcases hn.eq_or_lt with he|hn
    · subst n
      rw [h₂]
      refine Finset.sum_nonpos (fun i hi => ?_)
      rw [h₀ i (Finset.mem_range.mp hi)]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) (by linarith only [h,hx])
    exact stop_early hx z hn

end FlatContainers.Riesz.Ladder
#print axioms FlatContainers.Riesz.Ladder.characterization
