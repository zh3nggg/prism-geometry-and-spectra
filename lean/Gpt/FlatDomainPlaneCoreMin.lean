import Gpt.FlatDomainPlaneCoreNorm

/-!
Coincidence of two min–max conventions on every nonempty open set.
Neither bounded volume nor discreteness of the spectrum is needed.
-/
noncomputable section
namespace FlatContainers.PlaneCore
open MeasureTheory Set Filter Variational Sob
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set E} {d j : ℕ}

variable [MeasurableSpace E] {μ : Measure E} {e : Fin d → E} {a b : ℝ}

def levels (μ : Measure E) (e : Fin d → E) (U : Set E) (j : ℕ) :=
  {a : ℝ | ∃ W : Submodule ℝ (E → ℝ), W ≤ core U ∧ Module.finrank ℝ W = j ∧
    ∀ f ∈ W, kinetic μ e f ≤ a * mass μ f}

def realPrice (μ : Measure E) (e : Fin d → E) (U : Set E) (j : ℕ) :=
  sInf (levels μ e U j)

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

lemma admissible (hj : 0 < j) (ha : a ∈ levels μ e U j) :
    a ∈ (full μ e U).admissible j := by
  obtain ⟨W,hw,hn,he⟩ := ha
  have : Module.Finite ℝ W := Module.finite_of_finrank_pos (by rwa [hn])
  let B : (Fin j → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by simp [hn])
  let R := frame μ e U
  let L : (Fin j → ℝ) →ₗ[ℝ] core U := (Submodule.inclusion hw).comp B.toLinearMap
  have hi : Function.Injective L := (Submodule.inclusion_injective hw).comp B.injective
  have hh (x : Fin j → ℝ) :
      ‖(smooth μ e U).gradient (R.view (L x))‖^2 ≤ a*‖R.view (L x)‖^2 := by
    rw [show R = frame μ e U from rfl,frame_cost,frame_mass]
    exact he _ (B x).property
  have hp : 0 ≤ a := by
    have hz : (fun _ : Fin j => (1:ℝ)) ≠ 0 :=
      fun h => one_ne_zero (congrFun h ⟨0,hj⟩)
    have hne : R.view (L (fun _ => 1)) ≠ 0 := by
      intro h
      exact hz (hi (R.inj (by rw [map_zero,map_zero,h])))
    exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (hh (fun _ => 1)))
      (sq_pos_of_pos (norm_pos_iff.mpr hne))
  exact from_smooth Subset.rfl (R.to_complex L hi hp hh)

lemma compact_to_real (ha : a ∈ prices μ e U j) (hab : a < b) :
    b ∈ levels μ e U j := by
  obtain ⟨L,_,hs,ha⟩ := ha
  obtain ⟨B,hB,he⟩ := (frame μ e L).to_real ha hab
  let W := (core L).subtype.comp B
  have hw : Function.Injective W := Subtype.val_injective.comp hB
  refine ⟨W.range,?_,(LinearMap.finrank_range_of_inj hw).trans (by simp),?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨hf,hc,ht⟩ := (B x).property
    exact ⟨hf,hc,ht.trans hs⟩
  · rintro _ ⟨x,rfl⟩
    have hh := he x
    rw [frame_cost,frame_mass] at hh
    exact hh

theorem realPrice_eq [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] (e : Fin d → E)
    (hu : IsOpen U) (hne : U.Nonempty) (hj : 0 < j) :
    realPrice μ e U j = (full μ e U).level j := by
  have hc := compact_trials μ e hu hne j
  have hn : (levels μ e U j).Nonempty := by
    obtain ⟨a,ha⟩ := hc
    exact ⟨a+1,compact_to_real ha (lt_add_one a)⟩
  have hb : BddBelow (levels μ e U j) := ⟨0,fun _ ha => (admissible hj ha).1⟩
  refine le_antisymm ?_ (le_csInf hn (fun _ ha => (full μ e U).minmax (admissible hj ha)))
  rw [core_law]
  refine le_csInf hc ?_
  intro a ha
  by_contra! h
  obtain ⟨b,hab,hb'⟩ := exists_between h
  exact hb'.not_ge (csInf_le hb (compact_to_real ha hab))

end FlatContainers.PlaneCore
#print axioms FlatContainers.PlaneCore.realPrice_eq

