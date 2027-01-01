import Gpt.FlatDomainPhaseCells
import Gpt.FlatDomainPhaseDisk
import Mathlib.Topology.UrysohnsLemma

/-!
A continuous horizontal width dominating the projected support of
a compactly supported planar test. Its integral is bounded by the
area of one period, even when every period of the test is occupied.
-/
noncomputable section
namespace FlatContainers.Phase.Scalar
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {q : ℕ} {g : Point → ℝ}

structure Cover (c : Deck) (q : ℕ) (g : Point → ℝ) (U : Region) where
  χ : Point → ℝ
  cont : Continuous χ
  compact : HasCompactSupport χ
  unit : ∀ z, χ z ∈ Icc 0 1
  outside : ∀ z ∉ U, χ z = 0
  covers : ∀ i < q, ∀ z, g (z+(i*c.P,0)) ≠ 0 → χ z = 1

lemma cover (ho : c.Opened U) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Cells.cut c q U) : Nonempty (Cover c q g U) := by
  let K := ⋃ i ∈ Finset.range q, (fun z : Point => z+(-(i*c.P),0)) '' tsupport g
  have hk : IsCompact K := (Finset.range q).isCompact_biUnion
    (fun _ _ => (show IsCompact (tsupport g) from hc).image (by fun_prop))
  have hi : K ⊆ U := by
    intro x hx
    obtain ⟨i,_,z,hz,rfl⟩ := mem_iUnion₂.mp hx
    exact (Cells.back_periodic c ho.per i z).mpr (hs hz).1
  obtain ⟨χ,h₁,h₀,hc',h₂⟩ := exists_continuous_one_zero_of_isCompact hk
    ho.opens.isClosed_compl (disjoint_compl_right_iff_subset.mpr hi)
  refine ⟨χ,χ.continuous,hc',h₂,fun z hz => h₀ hz,fun i hi z hz => h₁ ?_⟩
  apply mem_iUnion₂.mpr
  refine ⟨i,Finset.mem_range.mpr hi,_,subset_tsupport g hz,?_⟩
  simp [add_assoc,show ((0,0):Point) = 0 from rfl]

namespace Cover
variable (A : Cover c q g U)

def width (y : ℝ) := ∫ x in (0:ℝ)..c.P, A.χ (x,y)

lemma continuous : Continuous A.width := by
  apply intervalIntegral.continuous_of_dominated_interval
    (F := fun y x => A.χ (x,y)) (bound := fun _ => 1)
  · exact fun y => (A.cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro y
    filter_upwards with x _
    rw [Real.norm_eq_abs,abs_of_nonneg (A.unit _).1]
    exact (A.unit _).2
  · exact intervalIntegrable_const
  filter_upwards with x _
  exact A.cont.comp (continuous_const.prodMk continuous_id)

lemma nonneg (y : ℝ) : 0 ≤ A.width y :=
  intervalIntegral.integral_nonneg c.pos.le (fun _ _ => (A.unit _).1)

lemma volume_prod :
    Integrable A.width ∧ (∫ y, A.width y) = ∫ z in Roll.band 0 c.P, A.χ z := by
  have he : A.width = fun y => ∫ x in Ioc 0 c.P, A.χ (x,y) := by
    funext y
    rw [width,intervalIntegral.integral_of_le c.pos.le]
  have hi : Integrable A.χ ((volume : Measure ℝ).restrict (Ioc 0 c.P) |>.prod volume) := by
    have hg : IntegrableOn A.χ (Ioc 0 c.P ×ˢ (univ : Set ℝ))
        ((volume : Measure ℝ).prod volume) :=
      (A.cont.integrable_of_hasCompactSupport A.compact).integrableOn
    simpa only [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] using hg
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm A.χ hi]
  have hb : Roll.band 0 c.P = Ioc 0 c.P ×ˢ (univ : Set ℝ) := by ext; simp [Roll.band]
  rw [hb]
  change _ = ∫ z in Ioc 0 c.P ×ˢ (univ : Set ℝ), A.χ z ∂(volume : Measure ℝ).prod volume
  rw [← Measure.prod_restrict,Measure.restrict_univ]

lemma total (ho : c.Opened U) : (∫ y, A.width y) ≤ area (c.slit U 0) := by
  have he : U.indicator A.χ = A.χ := by
    ext z
    by_cases hz : z ∈ U <;> simp [hz,A.outside]
  have ha : volume (Roll.band 0 c.P ∩ U) = volume (c.slit U 0) := by
    rw [inter_comm,c.slit_ae,zero_add]
  have hm : volume (Roll.band 0 c.P ∩ U) ≠ ⊤ := ha.trans_ne ho.base.finite
  rw [A.volume_prod.2,← he,setIntegral_indicator ho.opens.measurableSet]
  have h₀ : IntegrableOn A.χ (Roll.band 0 c.P ∩ U) :=
    (A.cont.integrable_of_hasCompactSupport A.compact).integrableOn
  have h₁ : IntegrableOn (fun _ : Point => (1:ℝ)) (Roll.band 0 c.P ∩ U) :=
    integrableOn_const hm
  refine (integral_mono h₀ h₁ (fun x => (A.unit x).2)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,Measure.real,ha]
  rfl

end Cover
end FlatContainers.Phase.Scalar
