import Gpt.YangDimensionStability
import Gpt.YangDimensionRepeated
import Gpt.FlatDomainRowsExtend

/-!
Sharp coefficients for numerical symmetric moment matrices.
Realization asserts the two row moments. No geometric domain or
commuting family of coordinate multiplication operators is asserted.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Realization

open Energy Window FlatContainers.Riesz.Reconstruction

variable {d K : ℝ} {F : ℕ → ℕ → ℝ}

def Member (d : ℝ) (a : ℕ → ℝ) :=
  a 0 = 1 ∧ Spectrum a ∧ Full d a

lemma scaled (hd : 0 < d) (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, poly d (a i) (a n)) = d*yang (4/d) a n := by
  rw [yang,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold poly
  field_simp

lemma scan_iff (hd : 0 < d) : Scan d a ↔ ∀ n, yang (4/d) a n ≤ 0 := by
  unfold Scan
  simp only [scaled hd]
  exact ⟨fun h i => nonpos_of_mul_nonpos_right (h i) hd,
    fun h i => mul_nonpos_of_nonneg_of_nonpos hd.le (h i)⟩

theorem member_iff (hd : 0 < d) : Member d a ↔ Admissible (4/d) a := by
  constructor
  · rintro ⟨h₀,h,hm⟩
    exact ⟨h₀,h.2.1,h.2.2,(scan_iff hd).mp ((equivalence hd h).2.mpr hm)⟩
  intro h
  have hh : Spectrum a := ⟨h.pos,h.mono,h.unbounded⟩
  exact ⟨h.start,hh,converse hd hh ((scan_iff hd).mpr h.inequalities)⟩

theorem finish (hd : 0 < d) (ha : Relaxed (4/d) a) (n : ℕ) :
    ∃ b, Member d b ∧ ∀ i ≤ n, b i = a i := by
  have hh : Prefix d a n :=
    ⟨ha.pos 0,fun _ _ hij _ => ha.mono hij,fun i _ =>
      (scan_iff hd).mpr ha.inequalities i⟩
  obtain ⟨b,⟨hb,he⟩,hf⟩ := (finite_exact hd).mp hh
  exact ⟨b,⟨(he 0 (Nat.zero_le _)).trans ha.start,hb,hf⟩,he⟩

def Maximum (d : ℝ) (n : ℕ) (a : ℕ → ℝ) :=
  Member d a ∧ ∀ b, Member d b → b n ≤ a n

theorem maximum_iff (hd : 0 < d) :
    Maximum d n a ↔ Member d a ∧ Peak (4/d) n a := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,relax ((member_iff hd).mp ha),?_⟩
    intro b hb
    obtain ⟨u,hu,he⟩ := finish hd hb n
    exact (he _ le_rfl).ge.trans (h u hu)
  rintro ⟨ha,h⟩
  exact ⟨ha,fun b hb => h.upper b (relax ((member_iff hd).mp hb))⟩

theorem maximum_exists (hd : 0 < d) (n : ℕ) :
    ∃ a : ℕ → ℝ, Maximum d n a := by
  obtain ⟨a,ha⟩ := peak_exists (show 0 < 4/d by positivity) n
  obtain ⟨b,hb,he⟩ := finish hd ha.good n
  exact ⟨b,hb,fun y hy =>
    (ha.upper _ (relax ((member_iff hd).mp hy))).trans_eq (he _ le_rfl).symm⟩

theorem prefix_unique (hd : 0 < d) (ha : Maximum d n a)
    (hb : Maximum d n b) (i : ℕ) (hi : i ≤ n) : a i = b i :=
  ((maximum_iff hd).mp ha).2.unique (by positivity)
    (relax ((member_iff hd).mp hb.1))
    (le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)) i hi

lemma of_weyl (hw : Weyl d a K) : law (4/d) a K := by
  unfold law normalized
  rw [show (4:ℝ)/d/2 = 2/d by ring]
  exact hw

def multiplier (d : ℝ) := 2*((d+4)/(2*d+4)) ^ (1+2/d)

lemma multiplier_eq (hd : 0 < d) : multiplier d = premium (4/d) := by
  rw [multiplier,premium,show (4:ℝ)/d/2 = 2/d by ring,
    show (1+4/d)/(2+4/d) = (d+4)/(2*d+4) by field_simp]

theorem near (hd : 0 < d) (ha : Best (4/d) a K) (hf : ∀ i, Member d (F i))
    (hl : Weyl d (diagonal F) (multiplier d*K)) : Tendsto F atTop (𝓝 a) := by
  rw [multiplier_eq hd] at hl
  exact stable (by positivity) ha (fun i => relax ((member_iff hd).mp (hf i))) (of_weyl hl)

/-- Maximum terminal levels and the unique Weyl maximizer.
Each row in the array F has a full matrix realization of its own.
No consistency between different rows of this array is required. -/
theorem order_of_optimization (hd : 0 < d) :
    ∃ (a : ℕ → ℝ) (K : ℝ), Member d a ∧ Weyl d a K ∧ 0 < K ∧
      (∀ b, Member d b → ∃ L, Weyl d b L ∧ L ≤ K ∧ (L = K ↔ b = a)) ∧
      (a = ladder (4/d) ↔ d ≤ 4) ∧
      (4 < d → ∃ n, yang (4/d) a n < 0) ∧
      1 < multiplier d ∧
      (∃ F : ℕ → ℕ → ℝ, ∀ n, Maximum d n (F n)) ∧
      (∀ F : ℕ → ℕ → ℝ, (∀ n, Maximum d n (F n)) →
        Weyl d (diagonal F) (multiplier d*K) ∧
        (∀ m n, 0 < m → m < n →
          F n n/(n:ℝ)^(2/d) < F m m/(m:ℝ)^(2/d))) ∧
      (∀ F : ℕ → ℕ → ℝ, (∀ n, Member d (F n)) →
        Weyl d (diagonal F) (multiplier d*K) → Tendsto F atTop (𝓝 a)) := by
  have hc : 0 < 4/d := by positivity
  obtain ⟨a,K,R,ha,hu,_,_,_,_,he⟩ := unique_best hc
  have hq := multiplier_eq hd
  choose F hf using (maximum_exists hd)
  refine ⟨a,K,(member_iff hd).mpr ha.good,to_weyl ha.limit,ha.positive,?_,
    he.trans (one_le_div hd),fun h => best_has_slack hc ((div_lt_one hd).2 h) ha,
    (premium_gt_one hc).trans_eq hq.symm,⟨F,hf⟩,?_,fun _ h => near hd ha h⟩
  · intro b hb
    have hh := (member_iff hd).mp hb
    obtain ⟨L,_,hl⟩ := universal_law hc (feasible hh)
    refine ⟨L,to_weyl hl,ha.greatest b (relax hh) _ hl,?_,?_⟩
    · intro h
      subst L
      exact hu _ hh hl
    · intro h
      subst b
      exact tendsto_nhds_unique hl ha.limit
  intro G hG
  have hh (n : ℕ) := ((maximum_iff hd).mp (hG n)).2
  rw [hq]
  refine ⟨to_weyl (diagonal_limit hc ha hh),?_⟩
  intro m n hm hi
  have hl := diagonal_strict hc hh hm hi
  unfold normalized diagonal at hl
  rwa [show (4:ℝ)/d/2 = 2/d by ring] at hl

#print axioms order_of_optimization
#print axioms member_iff
#print axioms prefix_unique
#print axioms near

end Realization

end FlatContainers.Yang
end
