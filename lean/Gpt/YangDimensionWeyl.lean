import Gpt.YangDimensionTransition
import Gpt.YangDimensionUnique

/-!
Extremizers for the abstract Yang inequalities. All dimensions
are real and strictly positive. Index zero is the first level.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

open Energy

theorem universal_law (hc : 0 < c) (ha : Feasible c a) :
    ∃ L, 0 ≤ L ∧ law c a L := by
  obtain ⟨G,hG,_,ht⟩ := ha.asymptotics hc
  refine ⟨coefficient c G,?_,ht⟩
  unfold coefficient
  positivity

theorem Improvement.beats (hc : 0 < c) (hi : Improvement c n)
    {R K : ℝ} (hr : law c (ladder c) R) (hR : 0 < R)
    (ha : Best c a K) : R < K := by
  obtain ⟨b,x,hb,_,_,_,_,hx,ht⟩ := hi
  refine lt_of_lt_of_le (b := x * R) (by nlinarith only [mul_pos (sub_pos.mpr hx) hR]) ?_
  apply ha.greatest b (relax hb)
  unfold law at hr ⊢
  apply (ht.mul hr).congr'
  exact Eventually.of_forall fun i => div_mul_div_cancel₀ (ladder_pos hc i).ne'

theorem unique_best (hc : 0 < c) :
    ∃ a K R, Best c a K ∧ (∀ b, Admissible c b → law c b K → b = a) ∧
      law c (ladder c) R ∧ 0 < R ∧ R ≤ K ∧ (R = K ↔ 1 ≤ c) ∧ (a = ladder c ↔ 1 ≤ c) := by
  obtain ⟨a,K,ha⟩ := best_exists hc
  obtain ⟨R,hR,hr⟩ := reference_law hc
  have he := ha.greatest _ (relax (ladder_admissible hc)) R hr
  have hh : R = K ↔ 1 ≤ c := by
    constructor
    · intro heq
      by_contra! h
      obtain ⟨k,hk⟩ := (strict_at_odd_steps hc h).exists
      exact (hk.beats hc hr hR ha).ne heq
    · intro h
      have hh := rigidity h ha.good (law_ratio hc hR hr ha.limit)
      exact le_antisymm he ((div_le_one hR).mp hh.1)
  refine ⟨a,K,R,ha,fun b hb ht => ha.unique hc hb ht,hr,hR,he,hh,?_,?_⟩
  · intro hx
    subst a
    exact hh.mp (tendsto_nhds_unique hr ha.limit)
  · intro h
    exact (ha.unique hc (ladder_admissible hc) ((hh.mpr h) ▸ hr)).symm

def Weyl (d : ℝ) (a : ℕ → ℝ) (L : ℝ) :=
  Tendsto (fun n : ℕ => a n/(n:ℝ)^(2/d)) atTop (𝓝 L)

lemma to_weyl {d : ℝ} (h : law (4/d) a x) : Weyl d a x := by
  unfold law normalized at h
  rw [show (4:ℝ)/d/2 = 2/d by ring] at h
  exact h

/-- Sharp optimization for a single infinite sequence. The conclusion
includes convergence for every normalized competitor, with no order,
positivity or divergence hypotheses. The unique optimum is ordered. -/
theorem sharp_weyl {d : ℝ} (hd : 0 < d) :
    ∃ (a : ℕ → ℝ) (K R : ℝ), Admissible (4/d) a ∧ Weyl d a K ∧
      Weyl d (ladder (4/d)) R ∧ 0 < R ∧ R ≤ K ∧
      (R = K ↔ d ≤ 4) ∧ (a = ladder (4/d) ↔ d ≤ 4) ∧
      (∀ b : ℕ → ℝ, b 0 = 1 → (∀ i, yang (4/d) b i ≤ 0) → ∃ L, Weyl d b L ∧ 0 ≤ L ∧
        L ≤ K ∧ (L = K ↔ b = a)) ∧
      (4 < d → ∀ᶠ k : ℕ in atTop, Improvement (4/d) (2*k+1)) := by
  have hc : 0 < 4/d := by positivity
  obtain ⟨a,K,R,ha,_,hr,hR,he,hi,hj⟩ := unique_best hc
  refine ⟨a,K,R,ha.good,to_weyl ha.limit,to_weyl hr,hR,he,hi.trans (one_le_div hd),
    hj.trans (one_le_div hd),?_,(critical_dimension hd).2.2.2⟩
  intro b hb hy
  have hw : Raw (4/d) b := ⟨hb,hy⟩
  obtain ⟨L,hL,ht⟩ := universal_law hc (hw.feasible hc)
  refine ⟨L,to_weyl ht,hL,ha.extremal.greatest b hw L ht,?_,?_⟩
  · intro hx
    subst L
    exact ha.extremal.unique hc hw ht
  · intro hx
    subst b
    exact tendsto_nhds_unique ht ha.limit

#print axioms sharp_weyl
#print axioms universal_law
#print axioms unique_best
#print axioms Energy.Optimal.ordered
#print axioms Energy.Optimal.unique
#print axioms Energy.Best.unique
#print axioms Energy.Feasible.asymptotics
#print axioms Energy.best_exists

end FlatContainers.Yang
end
