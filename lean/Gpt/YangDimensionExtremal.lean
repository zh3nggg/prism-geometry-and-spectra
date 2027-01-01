import Gpt.YangDimensionRaw

/-! Compactness and existence of a single asymptotically best sequence. -/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Energy

def superlevel (c : ℝ) (n : ℕ) :=
  {a : ℕ → ℝ | ∀ b : ℕ → ℝ, Raw c b → ∀ G : ℝ,
      Tendsto (normEnergy c b) atTop (𝓝 G) → G ≤ normEnergy c a n}

lemma superlevel_closed (c : ℝ) (n : ℕ) : IsClosed (superlevel c n) := by
  unfold superlevel
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_normEnergy c n)

lemma feasible_level (hc : 0 < c) (hn : shift c < n) :
    (rawDomain c ∩ superlevel c n).Nonempty := by
  obtain ⟨a,ha,hh⟩ := (raw_compact hc).exists_isMaxOn
    (show (rawDomain c).Nonempty from ⟨_,(relax (ladder_admissible hc)).raw⟩)
    (continuous_normEnergy c n).continuousOn
  exact ⟨a,ha,fun b hb _ ht => (raw_bound hc hb hn ht).trans (hh hb)⟩

theorem maximal_energy (hc : 0 < c) :
    ∃ (a : ℕ → ℝ) (G : ℝ), Raw c a ∧ Tendsto (normEnergy c a) atTop (𝓝 G) ∧
      ∀ b : ℕ → ℝ, Raw c b → ∀ H : ℝ, Tendsto (normEnergy c b) atTop (𝓝 H) → H ≤ G := by
  obtain ⟨N,hN⟩ := (large c).exists
  let T (k : ℕ) := rawDomain c ∩ superlevel c (k+N)
  have he (k : ℕ) : shift c < (↑(k+N:ℕ) : ℝ) :=
    hN.trans_le (by exact_mod_cast Nat.le_add_left N k)
  have dec (k : ℕ) : T (k+1) ⊆ T k := by
    intro a ha
    have hr : Raw c a := ha.1
    refine ⟨ha.1,fun b hb x hx => (ha.2 b hb x hx).trans ?_⟩
    rw [show k+1+N=k+N+1 by omega]
    exact (hr.feasible hc).nonincrease hc (he k)
  have ne (k : ℕ) : (T k).Nonempty := feasible_level hc (he k)
  have cl (k : ℕ) : IsClosed (T k) := (raw_closed c).inter (superlevel_closed _ _)
  have ht : IsCompact (T 0) := (raw_compact hc).of_isClosed_subset (cl 0)
    (fun _ h => h.1)
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T dec ne ht cl
  have hh := Set.mem_iInter.mp ha
  have hf : Raw c a := (hh 0).1
  obtain ⟨G,_,hg,_⟩ := (hf.feasible hc).asymptotics hc
  refine ⟨a,G,hf,hg,?_⟩
  intro b hb H hH
  exact ge_of_tendsto ((tendsto_add_atTop_iff_nat N).mpr hg)
    (Eventually.of_forall fun i => (hh i).2 b hb H hH)

lemma coefficient_mono (hc : 0 < c) : Monotone (coefficient c) := by
  intro u v huv
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left huv (by positivity)) (by positivity))) (by positivity)

structure Optimal (c : ℝ) (a : ℕ → ℝ) (K : ℝ) : Prop where
  positive : 0 < K
  good : Raw c a
  limit : law c a K
  greatest : ∀ b : ℕ → ℝ, Raw c b → ∀ x, law c b x → x ≤ K

theorem optimal_exists (hc : 0 < c) : ∃ a K, Optimal c a K := by
  obtain ⟨a,G,ha,hg,hbest⟩ := maximal_energy hc
  obtain ⟨g,_,ht,hk⟩ := (ha.feasible hc).asymptotics hc
  have he := tendsto_nhds_unique ht hg
  subst g
  have hh (b : ℕ → ℝ) (hb : Raw c b) (x : ℝ) (hx : law c b x) : x ≤ coefficient c G := by
    obtain ⟨h,_,hh,h₁⟩ := (hb.feasible hc).asymptotics hc
    exact (tendsto_nhds_unique hx h₁).trans_le (coefficient_mono hc (hbest b hb h hh))
  obtain ⟨R,hR,hr⟩ := reference_law hc
  have hp := hR.trans_le (hh _ (relax (ladder_admissible hc)).raw R hr)
  exact ⟨a,_,hp,ha,hk,hh⟩

end Energy

end FlatContainers.Yang
end
