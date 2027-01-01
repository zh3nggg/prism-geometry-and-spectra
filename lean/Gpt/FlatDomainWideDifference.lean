import Gpt.FlatDomainWideJet

/-!
Symmetric differences of individual levels. The upper secant uses
the minimizing prefix of the longer length. The lower secant is a
convex combination of the two ways back to the starting phase.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll Gauge
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {v E t s : ℝ} {a b : UnitPhase} {k n : ℕ}

def levels (ho : c.Opened U) (hv : 0 < v) (i : ℕ) (s : ℝ) :=
  (lane ho hv (orbit c s)).z i

def F (ho : c.Opened U) (hv : 0 < v) (k : ℕ) (s : ℝ) :=
  (lane ho hv (orbit c s)).pre k

lemma circular (c : Deck) : Function.Periodic (orbit c) (2*c.freq) := by
  intro t
  apply Subtype.ext
  have hh : carrier (2*c.freq) c.step = 1 := by
    rw [carrier_eq]
    change Complex.exp (↑(2*(π/c.P)*c.P)*Complex.I) = _
    rw [mul_assoc,div_mul_cancel₀ _ c.pos.ne',Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  have he := orbit_step c t (t+2*c.freq)
  rw [add_sub_cancel_left,hh,one_mul] at he
  exact he.symm

lemma continuous_levels (ho : c.Opened U) (hv : 0 < v) (i : ℕ) :
    Continuous (levels ho hv i) := by
  convert (orbit_continuous ho hv i).pow 2 using 1
  funext t
  exact (Real.sq_sqrt ((lane ho hv (orbit c t)).pos i)).symm

lemma dominate (ho : c.Opened U) (hv : 0 < v) (k : ℕ) (s : ℝ) :
    ∃ B, ∀ t, F ho hv k (s+t) ≤ F ho hv k s + t*B + k*v*t^2 := by
  obtain ⟨B,hB⟩ := trial ho hv (orbit c s) k
  refine ⟨B,fun t => hB ?_⟩
  simpa only [add_sub_cancel_left] using orbit_step c s (s+t)

lemma across (ho : c.Opened U) (hv : 0 < v) (k : ℕ) (s t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ 2*c.freq) :
    F ho hv k s ≤ F ho hv k (s+t)+k*v*t*(2*c.freq-t) := by
  obtain ⟨B,hB⟩ := dominate ho hv k (s+t)
  have he : F ho hv k (s+2*c.freq) = F ho hv k s := by unfold F; rw [circular c s]
  have h₀ := hB (-t)
  have h₁ := hB (2*c.freq-t)
  rw [add_neg_cancel_right] at h₀
  rw [show s+t+(2*c.freq-t) = s+2*c.freq by ring,he] at h₁
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) c.pos_freq)
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left h₁ ht]

lemma separate (ho : c.Opened U) (hv : 0 < v) (k : ℕ) (s t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ c.freq) :
    levels ho hv k (s+t)+levels ho hv k (s-t) ≤
      2*(levels ho hv k s + 2*k*v*c.freq*t + v*t^2) := by
  obtain ⟨B,hB⟩ := dominate ho hv (k+1) s
  have he (r) : levels ho hv k r = F ho hv (k+1) r - F ho hv k r := by
    rw [levels,F,F,Ladder.pre_step,add_comm,add_sub_cancel_right]
  have h₀ := hB t
  have h₁ := hB (-t)
  have h₂ := across ho hv k s t ht (by linarith)
  have h₃ := across ho hv k s (2*c.freq-t) (by linarith) (by linarith)
  have h₄ : F ho hv k (s+(2*c.freq-t)) = F ho hv k (s-t) := by
    rw [show s+(2*c.freq-t) = s-t+2*c.freq by ring,F,F,circular c (s-t)]
  rw [h₄] at h₃
  rw [← sub_eq_add_neg] at h₁
  rw [he,he,he]
  push_cast at h₀ h₁
  linarith only [h₀,h₁,h₂,h₃]

lemma modulus (ho : c.Opened U) (hv : 0 < v) (k : ℕ) (s t : ℝ) :
    levels ho hv k (s+t) ≤ levels ho hv k s +
      2*√v*√(levels ho hv k s)*|t| + v*|t|^2 := by
  have hh := scaled ho hv (orbit_step c s (s+t)) k
  rw [add_sub_cancel_left] at hh
  have hi := (Real.sqrt_le_iff.mp hh).2
  unfold levels
  nlinarith only [hi,congrArg (fun x => x*|t|^2) (Real.sq_sqrt hv.le),
    Real.sq_sqrt ((lane ho hv (orbit c s)).pos k)]

lemma pair_modulus (ho : c.Opened U) (hv : 0 < v) (k : ℕ) (s t : ℝ) (ht : 0 ≤ t) :
    levels ho hv k (s+t)+levels ho hv k (s-t) ≤
      2*(levels ho hv k s + 2*√v*√(levels ho hv k s)*t + v*t^2) := by
  have h₀ := modulus ho hv k s t
  have h₁ := modulus ho hv k s (-t)
  rw [← sub_eq_add_neg,abs_neg,abs_of_nonneg ht] at h₁
  rw [abs_of_nonneg ht] at h₀
  linarith only [h₀,h₁]

end FlatContainers.Phase.Wide

