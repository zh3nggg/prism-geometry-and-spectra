import Gpt.FlatDomainOddGrowth

/-!
Physical planar levels on every finite-area open set obey the
ladder comparison. Exhaustion passes the untruncated polynomial
at each finite index directly to the limit.
-/
noncomputable section
namespace FlatContainers.Riesz.Ladder
open Real Set Filter Topology

variable {a : ℕ → ℝ} {n i j m : ℕ} {x z t : ℝ}

lemma polynomial_of_coordinates (M : Coordinates a)
    (ho : ∀ i j, 1 ≤ i → i ≤ j → a i ≤ a j) (n : ℕ) :
    polynomial a n (a (n+1)) ≤ 0 := by
  let z := a (n+1)
  have ht := M.yang (z := z) (n := n)
    (fun j hj => ho _ _ (Nat.succ_pos _) (Nat.succ_le_succ hj))
  have he : polynomial a n z = 3*R₂ a n z - 2*z*R₁ a n z := by
    unfold polynomial R₂ R₁
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hh : a (i+1) ≤ z := ho _ _ (Nat.succ_pos _) (Nat.succ_le_succ (Finset.mem_range.mp hi).le)
    rw [s,max_eq_left (sub_nonneg.mpr hh)]
    ring
  change polynomial a n z ≤ 0
  linarith only [he,ht]

lemma admissible_of_limit (h : Exhaustion a) (hp : 0 < a 1) (m : ℕ) : Admissible a m := by
  refine ⟨hp,?_⟩
  intro n _
  obtain ⟨b,hb,_,ho,hl⟩ := h
  have ht : Tendsto (fun k => polynomial (b k) n (b k (n+1))) atTop
      (𝓝 (polynomial a n (a (n+1)))) := by
    unfold polynomial
    refine tendsto_finsetSum _ (fun i _ => ?_)
    have h₀ := hl (n+1) (Nat.succ_pos _)
    have h₁ := hl (i+1) (Nat.succ_pos _)
    exact (h₀.sub h₁).mul (h₀.sub (h₁.const_mul 3))
  exact le_of_tendsto' ht fun k => polynomial_of_coordinates (hb k).some (ho k) n

end FlatContainers.Riesz.Ladder

namespace FlatContainers.Plane.Dirichlet.Odd
open Real MeasureTheory Set Filter Variational Sob Metric Riesz Riesz.Ladder

variable {U : Region} {n m : ℕ} {t : ℝ}

theorem yang (hu : Body U) (m : ℕ) : Admissible (eigen U) m := by
  have hc : Endpoint.S.Core H K :=
    coordinateCore (fun _ _ => rfl) Expansion.coordinates
  exact admissible_of_limit (hc.exhaustion hu) (Endpoint.S.positive hu le_rfl) m

theorem means (hu : Body U) (n : ℕ) :
    (∑ i ∈ Finset.range n, total (eigen U) (i+1)) ≤
      (∑ i ∈ Finset.range n, ((i:ℝ)+1)^2*eigen U 1) ∧
    total (eigen U) n ≤ ((n:ℝ)^2+1/4)*eigen U 1 :=
  ⟨weighted (yang hu n) (Nat.le_succ n),partial_sum (yang hu n) (Nat.le_succ n)⟩

theorem riesz (hu : Body U) (ht : t ≤ rung (eigen U 1) m) :
    R₂ (stair (eigen U 1)) m t ≤ R₂ (eigen U) m t :=
  comparison (yang hu m) ht

theorem endpoint (hu : Body U) (hm : 1 ≤ m) :
    9*R₂ (stair (eigen U 1)) m (2*eigen U (m+1)/3) ≤ m*eigen U (m+1)^2 ∧
    4*eigen U (m+1)^2 ≤ 9*m*eigen U 1*eigen U (m+1)+18*eigen U 1^2 ∧
    4*m*eigen U (m+1) ≤ (9*(m:ℝ)^2+8)*eigen U 1 := by
  have hp : 0 < eigen U (m+1) := Endpoint.S.positive hu (Nat.succ_pos _)
  exact ⟨terminal (yang hu m) hp hm,quadratic (yang hu m) hp hm,slope (yang hu m) hp hm⟩

end FlatContainers.Plane.Dirichlet.Odd
#print axioms FlatContainers.Plane.Dirichlet.Odd.yang
#print axioms FlatContainers.Plane.Dirichlet.Odd.means
#print axioms FlatContainers.Plane.Dirichlet.Odd.riesz
#print axioms FlatContainers.Plane.Dirichlet.Odd.endpoint
