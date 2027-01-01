import Gpt.FlatDomainCut
import Gpt.FlatDomainCommon

/-!
Comparison of the first k variational levels on one surviving domain.
A single choice of partition and threshold works for every prefix,
with multiplicities allowed throughout.
-/
noncomputable section
namespace FlatContainers.Variational
open Real MeasureTheory Sections Sections.Family
open scoped NNReal InnerProductSpace

variable {N j k : ℕ} {a : Fin j → ℝ} {μ E m z : ℝ}
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {f : Family} {p : Partition f.B (Slices.arcs E)}

def levelZ (t : ℝ) := Real.sinh (3*t/2)^2

lemma levelZ_pos {t : ℝ} (ht : 0 < t) : 0 < levelZ t := by
  apply sq_pos_of_pos
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)

theorem Cut.compare (hE : 18 ≤ E)
    {T : Form H K} {d : Modes f p a H K} (c : Cut d T z)
    (hp : f.EqualMass p) (hμ : 18 ≤ μ) (hμ' : μ ≤ E)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) (hz : 0 < z) (hm : m < 1)
    (hpay : 10/3 ≤ m*z) :
    Function.Injective c.R ∧
    (∀ x, (1-m)*‖T.gradient (c.R x)‖^2 ≤ (1-m/100)*μ*‖c.R x‖^2) ∧
    (1-m)*T.level j ≤ (1-m/100)*μ := by
  let b := (1-m/100)*μ/(1-m)
  have h₀ : 0 < 1-m := sub_pos.mpr hm
  have hb : 0 ≤ b :=
    div_nonneg (mul_nonneg (by linarith only [hm]) (by linarith only [hμ])) h₀.le
  have he (x : Coeff j) :
      ‖T.gradient (c.R x)‖^2 ≤ b * ‖c.R x‖^2 ↔
      (1-m)*‖T.gradient (c.R x)‖^2 ≤ (1-m/100)*μ*‖c.R x‖^2 := by
    unfold b
    rw [div_mul_eq_mul_div,le_div_iff₀ h₀,mul_comm _ (1-m)]
  have hs (x : Coeff j) (hx : ‖x‖ = 1) :
      0 < ‖c.R x‖^2 ∧ ‖T.gradient (c.R x)‖^2 ≤ b * ‖c.R x‖^2 := by
    rw [he]
    exact c.unit hE hp hμ hμ' ha hz hm hpay hx
  obtain ⟨hj,hc,_,hu⟩ := T.sphere c.R hb hs
  refine ⟨hj,fun x => (he x).mp (hc x),?_⟩
  rw [mul_comm (1-m)]
  exact (le_div_iff₀ h₀).mp hu

def prefixV (v : ℕ → ℝ) (j : ℕ) (i : Fin j) := v (i.val+1)

def Compatible (f : Family) (p : Partition f.B N)
    (t : ℝ) (T : Form H K) (v : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → ∃ d : Modes f p (prefixV v j) H K,
    Nonempty (Cut d T (levelZ t))

def Reduced (T : Form H K) (m : ℝ) (v : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k →
    (∃ R : Coeff j →ₗ[ℂ] T.domain, Function.Injective R ∧
      ∀ x, (1-m)*‖T.gradient (R x)‖^2 ≤ (1-m/100)*v j*‖R x‖^2) ∧
    (1-m)*T.level j ≤ (1-m/100)*v j

theorem reduction {t : ℝ} {T : Form H K} {v : ℕ → ℝ}
    (hE : 18 ≤ E) (hp : f.EqualMass p) (ht : f.GoodCut p t)
    (hv : ∀ j, 1 ≤ j → j ≤ k → 18 ≤ v j ∧ v j ≤ E)
    (ho : MonotoneOn v (Set.Icc 1 k))
    (hd : Compatible f p t T v k) :
    Reduced T (mass f.occupied p.δ t) v k := by
  intro j hj hj'
  obtain ⟨d,⟨c⟩⟩ := hd j hj hj'
  have ha (i : Fin j) : 0 ≤ prefixV v j i ∧ prefixV v j i ≤ v j := by
    have hi : i.val+1 ≤ j := i.isLt
    have hl := (hv _ (by omega) (hi.trans hj')).1
    exact ⟨le_trans (by norm_num) hl,ho ⟨by omega,hi.trans hj'⟩ ⟨hj,hj'⟩ hi⟩
  obtain ⟨hj₁,hall,hh⟩ := c.compare hE hp (hv j hj hj').1 (hv j hj hj').2 ha
    (levelZ_pos ht.positive) ht.survives ht.cost
  exact ⟨⟨c.R,hj₁,hall⟩,hh⟩

/-- The order of quantifiers is deliberate. Neither the target form
nor a list of eigenvalues is used to choose the cut. -/
theorem common_vector (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (hE : 18 ≤ E) (hh : Slices.price E ≤ f.length^2) :
    ∃ p : Partition f.B (Slices.arcs E), f.EqualMass p ∧
      ∃ t, f.GoodCut p t ∧
      ∀ (k : ℕ) (v : ℕ → ℝ) (T : Form H K),
        (∀ j, 1 ≤ j → j ≤ k → 18 ≤ v j ∧ v j ≤ E) →
        MonotoneOn v (Set.Icc 1 k) → Compatible f p t T v k →
        Reduced T (mass f.occupied p.δ t) v k := by
  obtain ⟨p,hp,t,ht⟩ := f.common hE hh
  exact ⟨p,hp,t,ht,fun _ _ _ => reduction hE hp ht⟩

end FlatContainers.Variational
#print axioms FlatContainers.Sections.Family.common
#print axioms FlatContainers.Variational.Modes.bounds
#print axioms FlatContainers.Variational.Cut.compare
#print axioms FlatContainers.Variational.common_vector
