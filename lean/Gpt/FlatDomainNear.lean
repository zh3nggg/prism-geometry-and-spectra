import Gpt.FlatDomainPacking

/-!
A finite two-cut proof of termination. Minimize the first eigenvalue
approximately among the unit-area competitors satisfying all current
bounds. A normalized restriction of a near-minimizer is still near
minimal whenever it improves the list. Every retained strip then has
area larger than any prescribed θ < 1 chosen before minimization.
-/
noncomputable section
namespace FlatContainers.Plane.Spectrum
open Real MeasureTheory Set
open scoped ENNReal Pointwise

variable {U V X Y Z : Region} {n : ℕ} {θ : ℝ}

def factor (θ : ℝ) := 1-(1-θ)/100

lemma factor_pos (hθ : 0 < θ) : 0 < factor θ := by
  unfold factor
  linarith only [hθ]

lemma factor_lt (hθ : θ < 1) : factor θ < 1 := by
  unfold factor
  linarith only [hθ]

variable (S : Spectrum)

def Near (n : ℕ) (θ : ℝ) (U : Region) : Prop :=
  ∀ Y, UnitArea Y → S.LE n Y U → factor θ*S.value U 1 < S.value Y 1

lemma approximate (hu : UnitArea U) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ V, UnitArea V ∧ S.LE n V U ∧ S.Near n θ V := by
  let A := {x : ℝ | ∃ Y, UnitArea Y ∧ S.LE n Y U ∧ S.value Y 1 = x}
  have ha : A.Nonempty := ⟨S.value U 1,U,hu,LE.refl S U,rfl⟩
  have hb : ∀ x ∈ A, (18:ℝ) ≤ x := by
    rintro _ ⟨Y,hy,_,rfl⟩
    exact S.lower hy
  have hd : 18 ≤ sInf A := le_csInf ha hb
  have hf := factor_pos hθ
  have hh : ∃ x ∈ A, factor θ*x < sInf A := by
    by_contra! h
    have hg : sInf A / factor θ ≤ sInf A := by
      apply le_csInf ha
      intro x hx
      rw [div_le_iff₀ hf,mul_comm x]
      exact h x hx
    rw [div_le_iff₀ hf] at hg
    exact (mul_lt_of_lt_one_right (by linarith only [hd] : 0 < sInf A)
      (factor_lt hθ')).not_ge hg
  obtain ⟨_,⟨V,hv,hvu,rfl⟩,hl⟩ := hh
  refine ⟨V,hv,hvu,?_⟩
  intro Y hy hey
  exact hl.trans_le (csInf_le ⟨18,hb⟩ ⟨Y,hy,hey.trans hvu,rfl⟩)

lemma Near.mono {S : Spectrum} (h : S.Near n θ U) (hθ : 0 < θ) (hn : 1 ≤ n)
    (hx : S.LE n X U) : S.Near n θ X := by
  intro Y hy hey
  refine lt_of_le_of_lt ?_ (h Y hy (hey.trans hx))
  exact mul_le_mul_of_nonneg_left (hx 1 le_rfl hn) (factor_pos hθ).le

lemma retain (hu : Body U) (hy : Body Y) (hz : Body Z)
    (h : S.Saved U Y n) (hs : Z ⊆ Y) (hv : S.LE n Z Y) : S.Saved U Z n := by
  intro i hi hin
  have h₁ := mul_le_mul_of_nonneg_left (hv i hi hin) hz.pos.le
  have h₂ := mul_le_mul_of_nonneg_left (h i hi hin) hz.pos.le
  have h₃ := mul_le_mul_of_nonneg_right (area_mono hy.toRegular hs) (S.positive hu hi).le
  apply le_of_mul_le_mul_left _ hy.pos
  linarith only [mul_le_mul_of_nonneg_left h₁ hy.pos.le,h₂,h₃]

lemma Near.large {S : Spectrum} (h : S.Near n θ U) (hn : 1 ≤ n)
    (hu : UnitArea U) (hy : Body Y) (hs : Y ⊆ U) (hc : S.Saved U Y n) :
    θ < area Y := by
  have hx := h _ (normal_unit hy) (smaller_bound hc hu hy hs)
  rw [S.value_normal hy le_rfl] at hx
  have hh := lt_of_lt_of_le hx (hc 1 le_rfl hn)
  have hl := lt_of_mul_lt_mul_right hh (S.positive hu.toBody le_rfl).le
  unfold factor at hl
  linarith only [hl]

end FlatContainers.Plane.Spectrum
