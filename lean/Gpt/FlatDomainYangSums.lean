import Gpt.FlatDomainYangPosition
import Gpt.FlatDomainYangTower

/-!
The first moment identity uses the wave expansion of the coordinate
multiple. The second moment estimate only uses Bessel's inequality
for its commutator source. The two planar coordinates together give
the exact input of the finite Yang cancellation.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Expansion
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace ComplexConjugate ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {n i j : ℕ}

namespace Position
variable {k : Fin 2} (p : Position U k) (hu : Body U)

lemma re_pair (a : ℝ) (z : ℂ) : (z * conj ((a:ℂ)*z)).re = a*‖z‖^2 := by
  rw [map_mul,Complex.conj_ofReal,mul_left_comm,Complex.mul_conj',
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

lemma term (i j : ℕ) :
    (⟪source k (vector hu i),p.entry hu i j • wave hu j⟫_ℂ).re =
      (eigen U (j+1) - eigen U (i+1))*p.square hu i j := by
  rw [inner_smul_right,← inner_conj_symm,p.exchange hu,re_pair]
  rfl

theorem first_sum (i : ℕ) :
    HasSum (fun j => (eigen U (j+1)-eigen U (i+1))*p.square hu i j) 1 := by
  have hh := resolve hu (p.T (vector hu i))
  rw [p.lift] at hh
  have he := Complex.hasSum_re (hh.mapL (innerSL ℂ (source k (vector hu i))))
  have hn := p.diagonal (vector hu i)
  have h1 : ‖(vector hu i).val‖ = 1 := unit hu i
  rw [h1,one_pow] at hn
  change HasSum (fun j => (⟪source k (vector hu i),p.entry hu i j • wave hu j⟫_ℂ).re)
    (⟪source k (vector hu i),p.X (vector hu i).val⟫_ℂ).re at he
  simp only [p.term,hn] at he
  exact he

lemma term_sq (i j : ℕ) :
    ‖⟪wave hu j,source k (vector hu i)⟫_ℂ‖^2 =
    (eigen U (j+1)-eigen U (i+1))^2*p.square hu i j := by
  rw [p.exchange hu,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem second_sum (i : ℕ) :
    ∃ c : ℝ, HasSum (fun j => (eigen U (j+1)-eigen U (i+1))^2*p.square hu i j) c ∧
      c ≤ 4*‖G U (vector hu i) k‖^2 := by
  have hh := ((orthonormal hu).inner_products_summable (source k (vector hu i))).hasSum
  have he := (orthonormal hu).tsum_inner_products_le (source k (vector hu i))
  rw [source_norm] at he
  refine ⟨_,?_,he⟩
  exact hh.congr_fun (fun j => (p.term_sq hu i j).symm)

end Position

lemma energy (hu : Body U) (i : ℕ) :
    ‖G U (vector hu i)‖^2 = eigen U (i+1) := by
  have h := modes hu i (vector hu i)
  have hn : ‖(vector hu i).val‖ = 1 := unit hu i
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (vector hu i).val,hn] at h
  have he : (⟪G U (vector hu i),G U (vector hu i)⟫_ℂ).re =
      ‖G U (vector hu i)‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (G U (vector hu i))
  rw [← he,h]
  simp

theorem coordinates (hu : Body U) (hU : Bornology.IsBounded U) :
    Nonempty (Riesz.Coordinates (eigen U)) := by
  obtain ⟨p⟩ := position hU 0
  obtain ⟨q⟩ := position hU 1
  refine ⟨⟨fun i j => p.square hu i j + q.square hu i j,?_,?_,?_,?_⟩⟩
  · intro i j
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro i j
    rw [p.symmetric hu i j,q.symmetric hu i j]
  · intro i
    simpa only [mul_add,one_add_one_eq_two] using (p.first_sum hu i).add (q.first_sum hu i)
  · intro i
    obtain ⟨a,ha,ha'⟩ := p.second_sum hu i
    obtain ⟨b,hb,hb'⟩ := q.second_sum hu i
    refine ⟨a+b,?_,?_⟩
    · simpa only [mul_add] using ha.add hb
    · rw [← energy hu i,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,mul_add]
      exact add_le_add ha' hb'

end FlatContainers.Plane.Dirichlet.Expansion
#print axioms FlatContainers.Plane.Dirichlet.Expansion.Position.first_sum
#print axioms FlatContainers.Plane.Dirichlet.Expansion.Position.second_sum
#print axioms FlatContainers.Plane.Dirichlet.Expansion.coordinates
