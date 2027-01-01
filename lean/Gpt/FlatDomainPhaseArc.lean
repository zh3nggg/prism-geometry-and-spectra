import Gpt.FlatDomainPhaseWidth

/-!
Both arcs of the horizontal circle contribute to the total variation
when the projected test misses a point.
-/
noncomputable section
namespace FlatContainers.Phase.Scalar
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {P : ℝ} {F f H : ℝ → ℝ}

lemma oscillation (hd : ∀ t, HasDerivAt F (f t) t) (hf : Continuous f)
    (hc : Continuous H) (hw : ∀ t, |f t| ≤ H t) {s t : ℝ} (h : s ≤ t) :
    |F t-F s| ≤ ∫ x in s..t, H x := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hf.intervalIntegrable s t)]
  have he := intervalIntegral.norm_integral_le_integral_norm h (f:=f) (μ:=volume)
  simp only [Real.norm_eq_abs] at he
  exact he.trans (intervalIntegral.integral_mono_on h
    (hf.abs.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (fun x _ => hw x))

lemma both_arcs (hd : ∀ t, HasDerivAt F (f t) t) (hf : Continuous f)
    (hc : Continuous H) (hw : ∀ t, |f t| ≤ H t) (he : F 0 = F P)
    {x z : ℝ} (hx : x ∈ Icc 0 P) (hz : z ∈ Icc 0 P) (hfz : F z = 0) :
    2*F x ≤ ∫ t in (0:ℝ)..P, H t := by
  have hh (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ P) :
      2*|F t-F s| ≤ ∫ u in (0:ℝ)..P, H u := by
    have h₀ := oscillation hd hf hc hw hs
    have h₁ := oscillation hd hf hc hw hst
    have h₂ := oscillation hd hf hc hw ht
    have h₃ : |F t-F s| ≤ |F s-F 0| + |F P-F t| := by
      rw [abs_sub_comm (F t),he]
      exact abs_sub_le _ _ _
    have ha := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hc.intervalIntegrable (0:ℝ) s) (hc.intervalIntegrable s t)
    have hb := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hc.intervalIntegrable (0:ℝ) t) (hc.intervalIntegrable t P)
    linarith only [h₀,h₁,h₂,h₃,ha,hb]
  rcases le_total z x with h|h
  · have h' := hh z x hz.1 h hx.2
    rw [hfz,sub_zero] at h'
    linarith only [h',le_abs_self (F x)]
  have h' := hh x z hx.1 h hz.2
  rw [hfz,zero_sub,abs_neg] at h'
  linarith only [h',le_abs_self (F x)]

variable (c : Deck)

def cyclic (q : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range q, g (x+i*c.P)

lemma cyclic_cont (q : ℕ) (hf : Continuous f) : Continuous (cyclic c q f) := by
  unfold cyclic
  fun_prop

lemma cyclic_deriv (q : ℕ) (hd : ∀ t, HasDerivAt F (f t) t) (x : ℝ) :
    HasDerivAt (cyclic c q F) (cyclic c q f x) x := by
  apply HasDerivAt.fun_sum (u:=Finset.range q) (A:=fun i y => F (y+i*c.P)) (A':=fun i => f (x+i*c.P))
  intro i _
  simpa only [mul_one,Function.comp_def] using
    (hd (x+i*c.P)).comp x ((hasDerivAt_id' x).add_const (i*c.P))

lemma cyclic_end (q : ℕ) (h₀ : F 0 = 0) (h₁ : F (q*c.P) = 0) :
    cyclic c q F 0 = cyclic c q F c.P := by
  have he := Finset.sum_range_succ' (fun i => F (i*c.P)) q
  rw [Finset.sum_range_succ,h₁,Nat.cast_zero,zero_mul,h₀,add_zero,add_zero] at he
  simp only [cyclic,zero_add]
  exact he.trans (Finset.sum_congr rfl fun i _ => by rw [← Cells.cell_shift,add_comm])

lemma cyclic_bound (q : ℕ) (x : ℝ) :
    |cyclic c q f x| ≤ cyclic c q (fun y => |f y|) x :=
  Finset.abs_sum_le_sum_abs _ _

lemma cyclic_period (q : ℕ) (hf : Continuous f) :
    (∫ x in (0:ℝ)..c.P, cyclic c q f x) = ∫ x in (0:ℝ)..q*c.P, f x := by
  induction q with
  | zero => simp [cyclic]
  | succ n ih =>
    have he (x : ℝ) : cyclic c (n+1) f x = cyclic c n f x + f (x+n*c.P) :=
      Finset.sum_range_succ _ _
    have hh : Continuous (fun x : ℝ => f (x+n*c.P)) := by fun_prop
    simp_rw [he]
    rw [intervalIntegral.integral_add ((cyclic_cont c _ hf).intervalIntegrable _ _)
      (hh.intervalIntegrable _ _),ih,intervalIntegral.integral_comp_add_right,
      zero_add,add_comm c.P,Cells.cell_shift,
      intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

lemma cyclic_full (q : ℕ) (hf : Continuous f)
    (hs : ∀ x ∉ Ioo 0 (q*c.P), f x = 0) :
    (∫ x in (0:ℝ)..c.P, cyclic c q f x) = ∫ x, f x := by
  rw [cyclic_period c _ hf,intervalIntegral.integral_of_le
    (mul_nonneg (Nat.cast_nonneg _) c.pos.le)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hs x (fun h => hx (Ioo_subset_Ioc_self h)))

end FlatContainers.Phase.Scalar
