import Gpt.FlatDomainPhaseCaps

/-!
Comparison with a second ladder. Two artificial point masses implement a
piecewise affine lower bound on capped sums, so negative contributions to
the unweighted counting comparison are allowed right up to the test energy.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset
open Set (Icc)

def spike (x : ℝ) : FormSum where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma spike_apply (x : ℝ) (f : ℝ → ℝ) : spike x f = f x := rfl

def step (r x : ℝ) := if r ≤ x then (1:ℝ) else 0

def FiniteAt (D : FormSum) (E : ℝ) :=
  ∃ T : Finset ℝ, (∀ x ∈ T, x ∈ Icc 0 E) ∧ Supported D T

variable {T : Finset ℝ} {D : FormSum} {f : ℝ → ℝ} {b c E m s : ℝ}

lemma FiniteAt.add {F : FormSum} (h : FiniteAt D E) (k : FiniteAt F E) :
    FiniteAt (D+F) E := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A ∪ B,fun x hx => (mem_union.mp hx).elim (hA x) (hB x),?_⟩
  intro f g h₀ hf
  rw [LinearMap.add_apply,LinearMap.add_apply,h f g h₀ (fun x hx => hf x (mem_union_left _ hx)),
    k f g h₀ (fun x hx => hf x (mem_union_right _ hx))]

lemma FiniteAt.smul (h : FiniteAt D E) (a : ℝ) : FiniteAt (a • D) E := by
  obtain ⟨A,hA,h⟩ := h
  exact ⟨A,hA,fun f g h₀ hf => congrArg (a • ·) (h f g h₀ hf)⟩

lemma FiniteAt.sub {F : FormSum} (h : FiniteAt D E) (k : FiniteAt F E) :
    FiniteAt (D-F) E := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A ∪ B,fun x hx => (mem_union.mp hx).elim (hA x) (hB x),?_⟩
  intro f g h₀ hf
  rw [LinearMap.sub_apply,LinearMap.sub_apply,h f g h₀ (fun x hx => hf x (mem_union_left _ hx)),
    k f g h₀ (fun x hx => hf x (mem_union_right _ hx))]

lemma spike_finite (hx : b ∈ Icc 0 E) : FiniteAt (spike b) E :=
  ⟨{b},fun _ h => (mem_singleton.mp h).symm ▸ hx,fun _ _ _ h => h _ (mem_singleton_self _)⟩

lemma positive_steps (ht : ∀ x ∈ T, x ∈ Icc 0 E) (hs : Supported D T)
    (hD : ∀ r : ℝ, 0 < r → r ≤ E → 0 ≤ D (step r))
    (hf : f 0 = 0) (hm : MonotoneOn f (Icc 0 E)) : 0 ≤ D f := by
  induction T using Finset.induction_on_max generalizing D with
  | empty => exact ((hs f 0 hf (by simp)).trans (map_zero D)).symm.le
  | insert a T hl ih =>
    have ha := ht _ (mem_insert_self _ _)
    have ht' : ∀ x ∈ T, x ∈ Icc 0 E := fun x hx => ht _ (mem_insert_of_mem hx)
    have hn : (insert (0:ℝ) T).Nonempty := ⟨0,mem_insert_self _ _⟩
    let b := (insert (0:ℝ) T).max' hn
    have hb : b ∈ insert (0:ℝ) T := max'_mem _ _
    have hb' : ∀ x ∈ T, x ≤ b := fun x hx => le_max' _ _ (mem_insert_of_mem hx)
    have hb0 : 0 ≤ b := le_max' _ _ (mem_insert_self _ _)
    have hab : b ≤ a := (mem_insert.mp hb).elim (fun h => h.symm ▸ ha.1)
      (fun h => (hl _ h).le)
    have hs' : Supported (chop D b) T := by
      intro g h h₀ hh
      rw [chop_apply,chop_apply]
      apply hs
      · simpa only [min_eq_left hb0] using h₀
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · rw [min_eq_right hab]
        rcases mem_insert.mp hb with hi|hi
        · rwa [hi]
        exact hh _ hi
      · rw [min_eq_left (hb' _ hx)]
        exact hh _ hx
    have hD' : ∀ r : ℝ, 0 < r → r ≤ E → 0 ≤ chop D b (step r) := by
      intro r hr hr'
      rw [chop_apply]
      by_cases h : r ≤ b
      · simpa [step,le_min_iff,h] using! hD r hr hr'
      simp [step,le_min_iff,h,show D (fun _ => 0) = 0 from map_zero D]
    have hi := ih ht' hs' hD'
    rcases ha.1.eq_or_lt with h|h
    · have h₀ : D f = D 0 := by
        apply hs f 0 hf
        intro x hx
        have hx' : x ≤ a := (mem_insert.mp hx).elim (fun h => h.le) fun hx => (hl x hx).le
        rw [le_antisymm (hx'.trans h.ge) (ht x hx).1]
        exact hf
      rw [h₀,map_zero]
    have heq : D f = D ((fun x => f (min x b)) + (f a-f b) • step a) := by
      apply hs
      · simp [min_eq_left hb0,step,h.not_ge]
      intro x hx
      rcases mem_insert.mp hx with ha|hx
      · simp [ha,min_eq_right hab,step]
      · simp [min_eq_left (hb' x hx),step,(hl x hx).not_ge]
    rw [heq,map_add,map_smul,smul_eq_mul]
    exact add_nonneg hi (mul_nonneg (sub_nonneg.mpr (hm ⟨hb0,hab.trans ha.2⟩ ha hab))
      (hD _ h ha.2))

lemma FiniteAt.cap_pos (ht : FiniteAt D E) (hD : Cuts D E) (he : 0 ≤ E)
    (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ m : ℝ, 0 < m ∧ m * D id ≤ D (fun x => x ^ s) := by
  obtain ⟨T,ht,h⟩ := ht
  apply from_caps (f:=fun x => x ^ s) he (Real.zero_rpow hs.ne') _ _ ht h hD
  · intro x y z hx hxy hyz _
    exact (Real.concaveOn_rpow hs.le hs').slope_anti_adjacent (show x ∈ Set.Ici 0 from hx)
      (show z ∈ Set.Ici 0 from (hx.trans hxy.le).trans hyz.le) hxy hyz
  · exact fun _ hx _ _ hxy => Real.rpow_lt_rpow hx.1 hxy hs

namespace Ladder
variable {L Q : Ladder}

lemma finite (L : Ladder) (E : ℝ) : FiniteAt (L.eval E) E := by
  obtain ⟨T,hT,h⟩ := L.support E
  exact ⟨T,hT,fun f g _ => h f g⟩

lemma counts (L : Ladder) (E : ℝ) (hc : 0 ≤ c) :
    L.eval E (step c) = L.n (E-c) := by
  rw [act]
  have heq : ∀ i ∈ range (L.n E),
      step c (L.gap E i) = if i < L.n (E-c) then (1:ℝ) else 0 := by
    intro i _
    simp only [step,gap,L.lt_n]
    simp only [show c ≤ E-L.z i ↔ L.z i ≤ E-c from le_sub_comm]
  rw [sum_congr rfl heq,← sum_filter]
  have hf : {i ∈ range (L.n E) | i < L.n (E-c)} = range (L.n (E-c)) := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun hi => hi.trans_le (L.n_mono (sub_le_self E hc))
  simp [hf]

lemma cap_error (h : ∀ t : ℝ, 0 ≤ t → t < E → (L.n t:ℝ) - Q.n t ≤ m)
    (hc : c ∈ Icc 0 E) : -m*c ≤ Q.eval E (fun x => min x c) - L.eval E (fun x => min x c) := by
  have he : 0 ≤ E := hc.1.trans hc.2
  obtain ⟨T,hT,h'⟩ := ((Q.finite E).sub (L.finite E)).add
    ((spike_finite (show E ∈ Icc 0 E from ⟨he,le_rfl⟩)).smul m)
  have hh : ∀ r : ℝ, 0 < r → r ≤ E → 0 ≤ (Q.eval E - L.eval E + m • spike E) (step r) := by
    intro r hr hr'
    rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,spike_apply,smul_eq_mul,
      Q.counts E hr.le,L.counts E hr.le,step,ite_eq_left hr']
    linarith only [h _ (sub_nonneg.mpr hr') (sub_lt_self E hr)]
  have g := positive_steps (f:=fun x => min x c) hT h' hh (min_eq_left hc.1)
    (fun _ _ _ _ h => min_le_min_right c h)
  rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,spike_apply,smul_eq_mul,
    min_eq_right hc.2] at g
  linarith only [g]

lemma small_powers (he : 0 ≤ E) (hs : 0 < s) (hs' : s ≤ 1)
    (hc : ∀ c ∈ Icc 0 E, Q.mean (E-c) - L.mean (E-c) ≤ Q.mean E - L.mean E)
    (h : L.mean E < Q.mean E) : L.moment s E < Q.moment s E := by
  obtain ⟨m,hm,hf⟩ := ((Q.finite E).sub (L.finite E)).cap_pos (by
    intro r hr
    rw [LinearMap.sub_apply,Q.cap hr.1,L.cap hr.1]
    linarith only [hc r hr]) he hs hs'
  rw [LinearMap.sub_apply,LinearMap.sub_apply,Q.eval_id,L.eval_id] at hf
  exact sub_pos.mp ((mul_pos hm (sub_pos.mpr h)).trans_le hf)

lemma large_powers (he : 0 ≤ E) (hs : 1 ≤ s)
    (hc : ∀ t ∈ Icc 0 E, L.mean t ≤ Q.mean t)
    (h : L.mean E < Q.mean E) : L.moment s E < Q.moment s E := by
  obtain ⟨T,hT,h'⟩ := (Q.finite E).sub (L.finite E)
  apply sub_pos.mp
  apply from_tails he hT h' _ _ hs
  · intro r hr
    rw [LinearMap.sub_apply,Q.tail hr.1,L.tail hr.1]
    exact sub_nonneg.mpr (hc _ ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩)
  · rw [LinearMap.sub_apply,Q.eval_id,L.eval_id]
    exact sub_pos.mpr h

end Ladder
end FlatContainers.Phase

