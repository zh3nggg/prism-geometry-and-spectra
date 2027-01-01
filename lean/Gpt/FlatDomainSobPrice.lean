import Gpt.FlatDomainSobDomain
import Gpt.FlatDomainSobApprox
import Gpt.FlatDomainCore

/-!
The actual compact test form and the graph-closure form, with equality
of their variational prices on every finite coefficient space.
-/
noncomputable section
namespace FlatContainers.Sob
open MeasureTheory Set Filter Variational Plane.Spectrum
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {d j : ℕ} {e : Fin d → E} {U V : Set E} {a b : ℝ}

def full (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E) (U : Set E) :
    Form (Wave ℂ μ) (Grad ℂ μ d) :=
  ⟨H10 ℂ μ e U,grad ℂ μ e U⟩

def incl : dom (test ℂ μ e U) →ₗ[ℂ] H10 ℂ μ e U :=
  Submodule.inclusion (Submodule.map_mono test_le)

def smooth (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E) (U : Set E) :
    Form (Wave ℂ μ) (Grad ℂ μ d) :=
  ⟨dom (test ℂ μ e U),(grad ℂ μ e U).comp incl⟩

lemma test_range {p : Pair ℂ μ d} (hp : p ∈ test ℂ μ e U) :
    p ∈ (smooth μ e U).link.range := by
  let u : dom (test ℂ μ e U) := ⟨p.1,dom_iff.mpr ⟨p.2,hp⟩⟩
  have hh : grad ℂ μ e U (incl u) = p.2 := grad_eq (test_le hp)
  exact ⟨u,Prod.ext rfl hh⟩

lemma compact_family (w : Fin j → Pair ℂ μ d) (hw : ∀ i, w i ∈ test ℂ μ e U) :
    ∃ L : {L : Set E // IsCompact L ∧ L ⊆ U}, ∀ i, w i ∈ (smooth μ e L.val).link.range := by
  have hh (i : Fin j) : ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (w i).1 =ᵐ[μ] f ∧ ∀ l, (w i).2 l =ᵐ[μ] D (e l) f := hw i
  choose f hf hc hs hu hg using hh
  let L : Set E := ⋃ i, tsupport (f i)
  have hl : IsCompact L := isCompact_iUnion (fun i => hc i)
  have hsub : L ⊆ U := iUnion_subset hs
  exact ⟨⟨L,hl,hsub⟩,fun i => test_range ⟨f i,hf i,hc i,
    subset_iUnion (fun i => tsupport (f i)) i,hu i,hg i⟩⟩

lemma from_smooth (h : V ⊆ U) (ha : a ∈ (smooth μ e V).admissible j) :
    a ∈ (full μ e U).admissible j := by
  obtain ⟨ha,R,hr,he⟩ := ha
  let I : (smooth μ e V).domain →ₗ[ℂ] (full μ e U).domain :=
    (Submodule.inclusion (H10_mono h)).comp incl
  refine ⟨ha,I.comp R,?_,?_⟩
  · intro x y heq
    exact hr (Subtype.ext (congrArg (fun z : (full μ e U).domain => z.val) heq))
  · intro x
    have hh : (full μ e U).gradient ((I.comp R) x) = (smooth μ e V).gradient (R x) :=
      grad_restrict h (incl (R x))
    rw [hh]
    exact he x

lemma to_smooth (ha : a ∈ (full μ e U).admissible j) (hab : a < b) :
    ∃ L : Set E, IsCompact L ∧ L ⊆ U ∧ b ∈ (smooth μ e L).admissible j := by
  let B (L : {L : Set E // IsCompact L ∧ L ⊆ U}) := smooth μ e L.val
  obtain ⟨L,hl⟩ := (full μ e U).approximate B (test ℂ μ e U : Set (Pair ℂ μ d))
    (fun u => grad_mem u) compact_family ha hab
  exact ⟨L.val,L.property.1,L.property.2,hl⟩

def prices (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E) (U : Set E) (j : ℕ) :=
  {b : ℝ | ∃ L : Set E, IsCompact L ∧ L ⊆ U ∧ b ∈ (smooth μ e L).admissible j}

lemma prices_bdd (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E) (U : Set E) (j : ℕ) :
    BddBelow (prices μ e U j) := by
  refine ⟨0,?_⟩
  rintro a ⟨L,_,_,ha⟩
  exact ha.1

theorem core_law (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E) (U : Set E) (j : ℕ) :
    (full μ e U).level j = sInf (prices μ e U j) := by
  have hs : prices μ e U j ⊆ (full μ e U).admissible j := by
    rintro a ⟨L,_,hL,ha⟩
    exact from_smooth hL ha
  by_cases h : ((full μ e U).admissible j).Nonempty
  · obtain ⟨a,ha⟩ := h
    have he : (prices μ e U j).Nonempty := ⟨a+1,to_smooth ha (by linarith)⟩
    refine le_antisymm (le_csInf he (fun _ hb => (full μ e U).minmax (hs hb)))
      (le_csInf ⟨a,ha⟩ ?_)
    intro t ht
    by_contra! hlt
    obtain ⟨r,htr,hr⟩ := exists_between hlt
    exact hr.not_ge (csInf_le (prices_bdd μ e U j) (to_smooth ht htr))
  · have hh := Set.not_nonempty_iff_eq_empty.mp h
    apply congrArg sInf
    exact Subset.antisymm (by rw [hh]; exact empty_subset _) hs

end FlatContainers.Sob
