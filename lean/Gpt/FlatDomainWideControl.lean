import Gpt.FlatDomainWideGrid

/-!
Physical estimate on the whole spectrum of the scalar envelope.
All dependence on the circumference is in the single ratio ρ.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll Gauge
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {v E t s : ℝ} {a b : UnitPhase} {k n : ℕ}

open Cells

structure Control (L : Ladder) (D : ℝ → ℝ) (ρ : ℝ) : Prop where
  range : 0 ≤ ρ ∧ ρ ≤ 1/10
  forward : ∀ E : ℝ, 0 < E → ∀ k : ℕ,
    D E ≤ E^2/8-k*E+L.pre k+cost L ρ k
  back : ∀ E : ℝ, 0 < E → L.loss E ≤ D E
  lower : ∀ E : ℝ, 0 < E → E^2/(4*(1+√(1+3*E))) ≤ D E
  scale : ∀ E t : ℝ, 0 < t → t ≤ E → D t ≤ 7*t*(D E/E)
  less : ∀ E : ℝ, 0 < E → E/4-L.n E ≤ 64*(D E/E)
  more : ∀ E t : ℝ, 0 ≤ t → t < E →
    (L.n t:ℝ) ≤ t/4+(up ρ E-E)/4+88*(D (up ρ E)/up ρ E)

theorem from_sheets (ho : c.Opened U) (hv : 0 < v) (hr : ratio c v ≤ 1/10)
    (h : ∀ n, Sheet (book ho hv n) (n+2)) :
    Control (envelope ho hv) (deficit ho hv) (ratio c v) := by
  let D := deficit ho hv
  have hd (E : ℝ) (he : 0 < E) :
      Tendsto (fun n => debt (book ho hv n) (n+2) E) atTop (𝓝 (D E)) := ordinary ho hv he.le
  have hp := ratio_pos c hv
  refine ⟨⟨hp.le,hr⟩,fun E _ k => forward ho hv E k,?_,?_,?_,?_,?_⟩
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
    have hh' := hh.add (fade (allowance ho hv E/(s-E)))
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
      (fade (allowance ho hv s/(s-up (ratio c v) t)))
    rw [add_zero] at hh'
    rw [← add_div]
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hh'
      (fun n => (top_secant ho hv t h₀.1 n).trans
        (add_le_add ((h n).more _ _ hs h₀.2) le_rfl))


def Long (c : Deck) (U : Region) := 10*π*area (c.slit U 0) ≤ c.P^2

lemma ratio_limit (h : Long c U) : ratio c (volumeScale c U) ≤ 1/10 := by
  have he : ratio c (volumeScale c U) = area (c.slit U 0)*π/c.P^2 := by
    unfold ratio volumeScale Deck.freq
    have := c.pos
    have := Real.pi_pos
    field_simp
  rw [he,div_le_iff₀ (sq_pos_of_pos c.pos)]
  unfold Long at h
  linarith only [h]

lemma long (ho : c.Opened U) (h : Long c U) : 4*√(volumeScale c U) < c.P := by
  have hv := scale_pos ho
  have ha : area (c.slit U 0) = volumeScale c U*π := (div_mul_cancel₀ _ Real.pi_pos.ne').symm
  have hh : 16*volumeScale c U < 10*π*area (c.slit U 0) := by
    rw [ha]
    have hi : 9 < π^2 := by nlinarith only [Real.pi_gt_three]
    nlinarith only [hv,mul_lt_mul_of_pos_left hi hv]
  apply lt_of_pow_lt_pow_left₀ 2 c.pos.le
  rw [mul_pow,Real.sq_sqrt hv.le]
  norm_num
  exact hh.trans_le h

theorem physical (g : Euclidean) (ho : c.Opened U) (hp : Long c U) :
    Control (envelope ho (scale_pos ho)) (deficit ho (scale_pos ho)) (ratio c (volumeScale c U)) :=
  from_sheets ho (scale_pos ho) (ratio_limit hp)
    (fun n => on_sheet g ho (long ho hp) (n+2) (Nat.succ_pos _))

end FlatContainers.Phase.Wide

