import Gpt.FlatDomainFamily

/-!
No equal-mass decomposition is assumed. The primitive of u² is continuous
and strictly increasing, so we can take all the required quantiles.
-/
noncomputable section
namespace FlatContainers.Sections.Family
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

variable (f : Family) {a b : ℝ} {N : ℕ}

def cumulative (x : ℝ) := ∫ s in Ioc 0 x, f.u s ^ 2

lemma zero : f.cumulative 0 = 0 := by simp [cumulative]

lemma endpoint : f.cumulative f.B = 1 := f.total

lemma diff (ha : 0 ≤ a) (hb : b ≤ f.B) (hab : a ≤ b) :
    f.cumulative b = f.cumulative a + f.occupied.real (Ioc a b) := by
  unfold cumulative
  rw [← f.occupied_arc le_rfl hb, ← f.occupied_arc le_rfl (hab.trans hb),
    ← measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc ha hab]

lemma strict : StrictMonoOn f.cumulative (Icc 0 f.B) := by
  intro a ha b hb hab
  rw [f.diff ha.1 hb.2 hab.le]
  exact lt_add_of_pos_right _ (f.occupied_pos ha.1 hb.2 hab)

def EqualMass (p : Partition f.B N) : Prop :=
  ∀ i < N, f.occupied.real (p.arc i) = 1/(N:ℝ)

theorem quantiles (hN : 1 ≤ N) : ∃ p : Partition f.B N, f.EqualMass p := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hc : ContinuousOn f.cumulative (Icc 0 f.B) :=
    intervalIntegral.continuousOn_primitive f.square
  have he (i : ℕ) : ∃ x ∈ Icc 0 f.B, f.cumulative x = (min i N:ℕ)/(N:ℝ) := by
    apply intermediate_value_Icc f.B_pos.le hc
    rw [f.zero, f.endpoint]
    exact ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast min_le_right i N)⟩
  choose e he hm using he
  have hv (i : ℕ) (hi : i ≤ N) : f.cumulative (e i) = (i:ℝ)/N :=
    (hm i).trans (by rw [min_eq_left hi])
  have hs : e 0 = 0 := by
    apply f.strict.injOn (he 0) (left_mem_Icc.mpr f.B_pos.le)
    rw [hv 0 (Nat.zero_le _),f.zero,Nat.cast_zero,zero_div]
  have hb : e N = f.B := by
    apply f.strict.injOn (he N) (right_mem_Icc.mpr f.B_pos.le)
    rw [hv N le_rfl,f.endpoint,div_self hn.ne']
  have ho : ∀ {i j : ℕ}, i < j → j ≤ N → e i < e j := by
    intro i j hij hj
    apply (f.strict.lt_iff_lt (he i) (he j)).mp
    rw [hv i (hij.le.trans hj),hv j hj]
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) hn
  refine ⟨⟨e,hs,hb,ho⟩,?_⟩
  intro i hi
  change f.occupied.real (Ioc (e i) (e (i+1))) = _
  have hx := f.diff (he i).1 (he (i+1)).2 (ho (Nat.lt_succ_self i) hi).le
  rw [hv i hi.le,hv (i+1) hi,Nat.cast_add,Nat.cast_one,add_div] at hx
  exact (add_left_cancel hx).symm

end FlatContainers.Sections.Family
