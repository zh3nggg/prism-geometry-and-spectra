import Gpt.FlatDomainPhasePair
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Two antipodal translates of a finite Fourier grid. The integer q can be
odd. Plane-to-line folding and line-to-plane reconstruction use the two
orthogonality identities in opposite directions.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

lemma self_conj (a : UnitPhase) : conj a.val * a.val = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,a.property]
  norm_num

lemma self_conj_pow (a : UnitPhase) (j : ℕ) :
    conj (a.val^j) * a.val^j = 1 := by rw [map_pow,← mul_pow,self_conj,one_pow]

namespace Grid
variable {q : ℕ}

def root (q : ℕ) := Complex.exp (2*π*Complex.I/q)

lemma primitive (hq : 0 < q) : IsPrimitiveRoot (root q) q :=
  Complex.isPrimitiveRoot_exp _ hq.ne'

def phase (a : UnitPhase) (i : Fin q) : UnitPhase :=
  ⟨a.val * root q ^ i.val,by
    rw [norm_mul,a.property,norm_pow,(primitive (show 0 < q from Nat.zero_lt_of_lt i.isLt)).norm'_eq_one
      (Nat.zero_lt_of_lt i.isLt).ne',one_pow,one_mul]⟩

lemma phase_other (a : UnitPhase) (i : Fin q) :
    phase (other a) i = other (phase a i) := by
  apply Subtype.ext
  exact neg_mul _ _

lemma fourier (i j : Fin q) :
    ∑ k : Fin q, conj ((root q ^ i.val)^k.val) * (root q ^ j.val)^k.val =
      if i = j then (q:ℂ) else 0 := by
  have hh : 0 < q := Nat.zero_lt_of_lt i.isLt
  have h := primitive hh
  let a : UnitPhase := ⟨root q ^ i.val,by rw [norm_pow,h.norm'_eq_one hh.ne',one_pow]⟩
  let b := root q ^ j.val
  change (∑ k : Fin q, conj (a.val^k.val)*b^k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => conj (a.val^k)*b^k)]
  by_cases he : i = j
  · have hb : b = a.val := by unfold b a; rw [he]
    rw [hb,ite_eq_left he]
    simp only [self_conj_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rw [ite_eq_right he]
  let w := conj a.val*b
  have hw : w ≠ 1 := by
    intro ht
    have hh : a.val = b := by
      calc
        a.val = a.val*(conj a.val*b) := by rw [show conj a.val*b=1 from ht,mul_one]
        _ = b := by rw [← mul_assoc,mul_comm _ (conj a.val),self_conj,one_mul]
    exact he (Fin.ext (h.pow_inj i.isLt j.isLt hh))
  have hz : w^q = 1 := by
    have ha : a.val^q = 1 := by
      change (root q ^ i.val)^q = _
      rw [← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
    have hb : b^q = 1 := by
      unfold b
      rw [← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
    rw [show w=conj a.val*b from rfl,mul_pow,← map_pow,ha,hb,map_one,one_mul]
  have hs : ∑ k ∈ Finset.range q, w^k = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hw)
    rw [geom_sum_mul,hz,sub_self]
  simpa only [w,map_pow,mul_pow] using hs

lemma rows (a : UnitPhase) (i j : Fin q) :
    ∑ k : Fin q, conj ((phase a i).val^k.val)*(phase a j).val^k.val =
      if i = j then (q:ℂ) else 0 := by
  rw [← fourier i j]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold phase
  simp only [mul_pow,map_mul]
  rw [mul_mul_mul_comm,self_conj_pow,one_mul]

lemma columns (a : UnitPhase) (i j : Fin q) :
    ∑ k : Fin q, conj ((phase a k).val^i.val)*(phase a k).val^j.val =
      if i = j then (q:ℂ) else 0 := by
  have hh (k : Fin q) :
      conj ((phase a k).val^i.val)*(phase a k).val^j.val =
        (conj (a.val^i.val)*a.val^j.val) *
          (conj ((root q ^ i.val)^k.val) * (root q ^ j.val)^k.val) := by
    have h₀ : (root q^k.val)^i.val=(root q^i.val)^k.val := by rw [← pow_mul,← pow_mul,mul_comm]
    have h₁ : (root q^k.val)^j.val=(root q^j.val)^k.val := by rw [← pow_mul,← pow_mul,mul_comm]
    unfold phase
    simp only [mul_pow,h₀,h₁,map_mul]
    rw [mul_mul_mul_comm]
  simp_rw [hh]
  rw [← Finset.mul_sum,fourier]
  by_cases h : i = j
  · rw [h,ite_eq_left rfl,self_conj_pow,one_mul]
  rw [ite_eq_right h,mul_zero]

theorem parseval {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (a : UnitPhase) (u : Fin q → X) :
    ∑ k : Fin q, ‖∑ i : Fin q, conj ((phase a k).val^i.val) • u i‖^2 =
      (q:ℝ) * ∑ i : Fin q, ‖u i‖^2 := by
  have he (k : Fin q) : ⟪∑ i : Fin q, conj ((phase a k).val^i.val) • u i,
      ∑ i : Fin q, conj ((phase a k).val^i.val) • u i⟫_ℂ =
      ∑ i : Fin q, ∑ j : Fin q,
        (conj ((phase a k).val^j.val)*(phase a k).val^i.val) * ⟪u i,u j⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left,inner_smul_right,starRingEnd_self_apply]
    ring
  have h : (∑ k : Fin q, ⟪∑ i : Fin q, conj ((phase a k).val^i.val) • u i,
      ∑ i : Fin q, conj ((phase a k).val^i.val) • u i⟫_ℂ) =
      (q:ℂ)*∑ i : Fin q, ⟪u i,u i⟫_ℂ := by
    simp_rw [he]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,columns]
    simp
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    at hr
  simp only [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  exact hr

end Grid
end FlatContainers.Phase

