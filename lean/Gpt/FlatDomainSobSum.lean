import Gpt.FlatDomainSobCoercive
import Gpt.FlatDomainSobParts

/-!
The inclusive counting function is additive on any pair of disjoint
open finite-area domains. Repeated eigenvalues are allowed at the
threshold. One inequality uses sums of trial spaces. For the other,
the list in the union injects into the two lists of the summands.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {U V : Region} {m n k : ℕ} {t : ℝ}

namespace Block

variable (b : Block U m t) (c : Block V n t)

def concatenate : Coeff m × Coeff n →ₗ[ℂ] Domain (U ∪ V) :=
  (merge U V).comp (b.R.prodMap c.R)

lemma concatenate_mass (hd : Disjoint U V) (x : Coeff m × Coeff n) :
    ‖b.concatenate c x‖^2 = ‖x.1‖^2 + ‖x.2‖^2 :=
  (mass_add hd (b.R x.1) (c.R x.2)).trans (by rw [b.norm,c.norm])

lemma concatenate_inj (hd : Disjoint U V) :
    Function.Injective (b.concatenate c) := by
  intro x y he
  have h : ‖b.concatenate c (x-y)‖^2 = 0 := by simp [he]
  rw [b.concatenate_mass c hd] at h
  have hh := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  exact sub_eq_zero.mp (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hh.1))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hh.2)))

include b c in
lemma concatenate_level (hd : Disjoint U V) (ht : 0 ≤ t) :
    eigen (U ∪ V) (m+n) ≤ t := by
  refine (form _).minmax ⟨ht,(b.concatenate c).comp (join m n).toLinearMap,
    (b.concatenate_inj c hd).comp (join m n).injective,?_⟩
  intro x
  let y := join m n x
  change ‖G (U ∪ V) (merge U V (b.R y.1,c.R y.2))‖^2 ≤
    t * ‖merge U V (b.R y.1,c.R y.2)‖^2
  rw [energy_add hd,mass_add hd,mul_add]
  exact add_le_add (b.upper _) (c.upper _)

def readings (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) :
    Domain (U ∪ V) →ₗ[ℂ] Coeff m × Coeff n :=
  (b.probe.comp (left hu hv hd)).prod (c.probe.comp (right hu hv hd))

lemma detect (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hb : t < eigen U (m+1)) (hc : t < eigen V (n+1)) (u : Domain (U ∪ V))
    (h : b.readings c hu hv hd u = 0)
    (he : ‖G (U ∪ V) u‖^2 ≤ t * ‖u‖^2) : u = 0 := by
  let v := left hu hv hd u
  let w := right hu hv hd u
  have hl : b.probe v = 0 := congrArg Prod.fst h
  have hr : c.probe w = 0 := congrArg Prod.snd h
  have hh : merge U V (v,w) = u := decompose hu hv hd u
  rw [← hh,energy_add hd,mass_add hd,mul_add] at he
  have hz : v = 0 := by
    by_contra hn
    exact (add_lt_add_of_lt_of_le (b.coercive hb hl hn) (c.lower hc hr)).not_ge he
  have hz' : w = 0 := by
    by_contra hn
    exact (add_lt_add_of_le_of_lt (b.lower hb hl) (c.coercive hc hr hn)).not_ge he
  rw [← hh,hz,hz']
  exact map_zero _

end Block

namespace FiniteBelow
variable (d : FiniteBelow) (h : Spans)
include h

theorem add_body (hu : Body U) (hv : Body V) (hd : Disjoint U V) (t : ℝ) :
    d.count (U ∪ V) t = d.count U t + d.count V t := by
  obtain ⟨b⟩ := d.block h hu.toRegular t
  obtain ⟨c⟩ := d.block h hv.toRegular t
  have he := hu.union hv
  obtain ⟨a⟩ := d.block h he.toRegular t
  apply le_antisymm
  · let Q := (b.readings c hu.opens hv.opens hd).comp a.R
    have hi : Function.Injective Q := by
      intro x y hh
      have hz : Q (x-y) = 0 := by simp [hh]
      have hp := b.detect c hu.opens hv.opens hd (d.next hu t) (d.next hv t)
        (a.R (x-y)) hz (a.upper _)
      have hn := a.norm (x-y)
      rw [hp,norm_zero] at hn
      exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
    simpa only [Coeff,Module.finrank_prod,finrank_euclideanSpace_fin]
      using LinearMap.finrank_le_finrank_of_injective hi
  · rcases Nat.eq_zero_or_pos (d.count U t + d.count V t) with hz|hz
    · rw [hz]; exact Nat.zero_le _
    have ht : 0 ≤ t := by
      rcases Nat.eq_zero_or_pos (d.count U t) with hu'|hu'
      · have hv' : 1 ≤ d.count V t := by omega
        exact (nonneg hv _).trans ((d.counts hv hv').mp le_rfl)
      · exact (nonneg hu _).trans ((d.counts hu hu').mp le_rfl)
    exact (d.counts he hz).mpr (b.concatenate_level c hd ht)

theorem add (hu : Regular U) (hv : Regular V) (hd : Disjoint U V) (t : ℝ) :
    d.count (U ∪ V) t = d.count U t + d.count V t := by
  rcases U.eq_empty_or_nonempty with hU|hU
  · simp [hU,d.empty]
  rcases V.eq_empty_or_nonempty with hV|hV
  · simp [hV,d.empty]
  exact d.add_body h ⟨hu,hU⟩ ⟨hv,hV⟩ hd t

end FiniteBelow
end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.FiniteBelow.add
