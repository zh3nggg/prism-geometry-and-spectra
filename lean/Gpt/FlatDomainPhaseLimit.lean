import Gpt.FlatDomainPhasePass

/-!
An auxiliary limit along one ultrafilter. Each cell estimate is
uniform, so no regularity or uniqueness of the limiting deficit is used.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

def sequence : Ultrafilter ℕ := Ultrafilter.of atTop

lemma disappears (x : ℝ) :
    Tendsto (fun n : ℕ => x/(n+2:ℕ)) (sequence : Filter ℕ) (𝓝 0) := by
  apply Tendsto.mono_left _ (Ultrafilter.of_le (atTop : Filter ℕ))
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

lemma some_limit (X : ℕ → Ladder) (h : ∀ n, Sheet (X n) (n+2)) :
    ∃ D : ℝ → ℝ, ∀ E, 0 < E →
      Tendsto (fun n => debt (X n) (n+2) E) (sequence : Filter ℕ) (𝓝 (D E)) := by
  suffices hh : ∀ E : ℝ, ∃ d : ℝ, 0 < E →
      Tendsto (fun n => debt (X n) (n+2) E) (sequence : Filter ℕ) (𝓝 d) by
    choose D hd using hh
    exact ⟨D,hd⟩
  intro E
  by_cases he : 0 < E
  · let f := fun n => debt (X n) (n+2) E
    have hh : Icc 0 (E^2/8) ∈ Ultrafilter.map f sequence := by
      apply Ultrafilter.mem_map.mpr
      exact Filter.Eventually.of_forall (f := (sequence : Filter ℕ)) (fun n => show
        debt (X n) (n+2) E ∈ Icc 0 (E^2/8) from
          ⟨(show 0 ≤ E^2/(4*(1+√(1+3*E))) by positivity).trans ((h n).lower E he),
          sub_le_self _ (div_nonneg ((X n).mean_pos E) (Nat.cast_nonneg _))⟩)
    obtain ⟨d,_,hd⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hh
    rw [Ultrafilter.coe_map] at hd
    exact ⟨d,fun _ => hd⟩
  exact ⟨0,fun h => False.elim (he h)⟩

lemma secant_step {ρ E t : ℝ} (hr : 0 < ρ) (ht : 0 ≤ t) (he : t < E) :
    up ρ t < t+(up ρ E-E) ∧ t+(up ρ E-E) ≤ up ρ E := by
  have hh := mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt ht he) (Real.sqrt_pos.mpr hr)
  unfold up
  constructor
  · nlinarith only [Real.sq_sqrt ht,Real.sq_sqrt (ht.trans he.le),hh]
  linarith

variable {c : Deck} {U : Region} {v : ℝ}

theorem connect (ho : c.Opened U) (hv : 0 < v) (hr : ratio c v ≤ 1/20)
    (h : ∀ n, Sheet (book ho hv n) (n+2)) :
    ∃ D, Bridge (envelope ho hv) D (ratio c v) := by
  obtain ⟨D,hd⟩ := some_limit (book ho hv) h
  have hp := ratio_pos c hv
  refine ⟨D,⟨hp.le,hr⟩,?_,?_,?_,?_,?_,?_⟩
  · intro E he k
    have hh := (tendsto_const_nhds (x:=E^2/8-k*E+(envelope ho hv).pre k+
      √(ratio c v*k*(envelope ho hv).pre k)+ratio c v*k)).add (disappears (allowance ho hv E))
    rw [add_zero] at hh
    exact le_of_tendsto_of_tendsto' (hd E he) hh (ahead ho hv he.le k)
  · intro E he
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hd E he) (back ho hv E)
  · intro E he
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hd E he) (fun n => (h n).lower E he)
  · intro E t ht hte
    exact le_of_tendsto_of_tendsto' (hd t ht)
      (((hd E (ht.trans_le hte)).div_const E).const_mul (7*t)) (fun n => (h n).scale E t ht hte)
  · intro E he
    let edge := (envelope ho hv).z ((envelope ho hv).n E)
    have h₀ : E < edge := (envelope ho hv).edge _
    let s := (E+edge)/2
    have hs : E < s := by unfold s; linarith
    have hs' : s < edge := by unfold s; linarith
    have hh := ((hd E he).div_const E).const_mul 64
    have hh' := hh.add (disappears (allowance ho hv E/(s-E)))
    rw [add_zero] at hh'
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hh'
    intro n
    linarith only [(h n).less E he,bottom_secant ho hv he.le hs hs' n]
  · intro E t ht he
    let s := t+(up (ratio c v) E-E)
    have h₀ : up (ratio c v) t < s ∧ s ≤ up (ratio c v) E := secant_step hp ht he
    have hs : 0 < s := (sq_nonneg _).trans_lt h₀.1
    have hh := ((hd _ (hs.trans_le h₀.2)).div_const (up (ratio c v) E)).const_mul 88
    have hh' := (tendsto_const_nhds (x:=s/4) |>.add hh).add
      (disappears (allowance ho hv s/(s-up (ratio c v) t)))
    rw [add_zero] at hh'
    rw [← add_div]
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hh'
      (fun n => (top_secant ho hv t h₀.1 n).trans
        (add_le_add ((h n).more _ _ hs h₀.2) le_rfl))

end FlatContainers.Phase.Cells
#print axioms FlatContainers.Phase.Cells.connect
