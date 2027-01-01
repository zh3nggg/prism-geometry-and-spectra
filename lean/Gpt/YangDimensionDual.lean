import Gpt.YangDimensionPrimal

/-!
The reverse certificate propagates an upper bound on a quadratic
objective. Nonnegative multipliers need not be optimal.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Arithmetic

open Energy Certificate

variable {d i p A U z S T C D H t : ℕ} {l : List ℕ}

def form (a : ℕ → ℝ) (i C D : ℕ) :=
  C*prefixSum a i^2 - D*squares a i

lemma scalar {r w h A z : ℝ} (hw : 0 < w) (hh : h^2 ≤ r*w) :
    2*h*A*z ≤ w*z^2 + r*A^2 := by
  apply le_of_mul_le_mul_left _ hw
  linarith only [sq_nonneg (w*z-h*A),mul_le_mul_of_nonneg_right hh (sq_nonneg A)]

lemma relax_test (hd : 0 < d) (ha : Relaxed (4/d) a) (i : ℕ) :
    (d:ℝ)*i*(a i)^2 + (d+4)*squares a i ≤ (2*d+4:ℝ)*prefixSum a i*a i := by
  have hh := ha.inequalities i
  rw [yang_expansion] at hh
  unfold squares
  field_simp at hh
  linarith only [hh]

lemma form_step (hd : 0 < d) (ha : Relaxed (4/d) a)
    (hw : 0 < d*i*t + D - C) :
    form a (i+1) C D ≤
      form a i (C + (C+(d+2)*t)*(C+(d+2)*t)/(d*i*t+D-C) + 1) (D+(d+4)*t) := by
  let w := d*i*t + D - C
  let L := C + (d+2)*t
  let r := L*L/w + 1
  have he : (w:ℝ) = d*i*(t:ℝ)+D-C := by
    have hh := Nat.sub_pos_iff_lt.mp hw
    unfold w
    rw [Nat.cast_sub hh.le]
    push_cast
    rfl
  have hf : (L:ℝ) = C+((d:ℝ)+2)*t := by unfold L; push_cast; rfl
  have hn : L*L ≤ r*w := by
    have hh := (Nat.div_lt_iff_lt_mul (k := w) hw).mp (Nat.lt_succ_self (L*L/w))
    exact hh.le
  have hl : (L:ℝ)^2 ≤ r*(w:ℝ) := by rw [sq]; exact_mod_cast hn
  have hq := scalar (A := prefixSum a i) (z := a i)
    (show (0:ℝ) < w by exact_mod_cast hw) hl
  rw [he,hf] at hq
  change form a (i+1) C D ≤ form a i (C+L*L/w+1) (D+(d+4)*t)
  rw [Nat.add_assoc C _ 1,form,form,prefixSum_succ,squares_next,
    Nat.cast_add C r,Nat.cast_add D,Nat.cast_mul (d+4),Nat.cast_add d,Nat.cast_ofNat]
  linarith only [hq,mul_le_mul_of_nonneg_left (relax_test hd ha i)
    (Nat.cast_nonneg (α := ℝ) t)]

theorem dual_sound (hd : 0 < d) (ha : Relaxed (4/d) a)
    (hb : dual d H i C D l = true) :
    form a (i+1) C D ≤ H := by
  induction l generalizing i C D with
  | nil =>
    simp only [dual,Bool.and_eq_true,decide_eq_true_eq] at hb
    obtain ⟨rfl,hh⟩ := hb
    simp [form,prefixSum,squares,ha.start]
    have hx : (C:ℝ) ≤ H + (D:ℝ) := by exact_mod_cast hh
    linarith only [hx]
  | cons t l ih =>
    simp only [dual,Bool.and_eq_true,decide_eq_true_eq] at hb
    have hh := ih hb.2
    rw [Nat.sub_add_cancel hb.1.1] at hh
    exact (form_step hd ha hb.1.2).trans hh

theorem upper_energy (hd : 0 < d) (hs : 0 < S) (ha : Relaxed (4/d) a)
    (hb : dual d H i ((2*d+4)*S) (2*(i+1)*d*S) l = true) :
    energy (4/d) a (i+1) ≤ H / ((d:ℝ)*S) := by
  have he := dual_sound hd ha hb
  rw [form,squares] at he
  push_cast at he
  rw [energy]
  push_cast
  field_simp
  linarith only [he]

theorem upper_sum (hd : 0 < d) (hs : 0 < S) (ha : Relaxed (4/d) a)
    (hb : dual d H i (d*S) 0 l = true) :
    prefixSum a (i+1)^2 ≤ H / ((d:ℝ)*S) := by
  have he := dual_sound hd ha hb
  rw [form,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_mul] at he
  rw [le_div_iff₀ (by positivity)]
  linarith only [he]

end Arithmetic

end FlatContainers.Yang
end
