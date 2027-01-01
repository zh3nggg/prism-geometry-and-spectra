import Gpt.FlatDomainParetoUnrestricted

/-!
Test any family of cylindrical levels. The family can be infinite
and can mix ranks, holonomies and indices. The range is imposed
only on the input. The output is a single same-area competitor
on the very same cylinder.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Pareto
open Real MeasureTheory Set Filter Sections Slices Cylinder Deck Quota Dirichlet Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

structure Probe where
  d : ℕ
  hd : 1 ≤ d
  α : Fin d → Phase
  j : ℕ
  hj : 1 ≤ j

variable {U Y : Region} {x E t g V F : ℝ} {n : ℕ} (c : Deck) {J : Set Probe}

namespace Probe

def order (q : Probe) := index q.d q.j

def level (q : Probe) (c : Deck) (U : Region) := (c.bundle q.α).level U q.j

def operator {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (R : X ≃ₗᵢ[ℂ] X) {r : ℕ} (h : Module.finrank ℂ X = r) (hr : 1 ≤ r)
    {j : ℕ} (hj : 1 ≤ j) : Probe :=
  ⟨r,hr,(Classical.choice (frame R h)).α,j,hj⟩

theorem operator_level {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] (R : X ≃ₗᵢ[ℂ] X) {r : ℕ} (h : Module.finrank ℂ X = r)
    (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) (U : Region) :
    (operator R h hr hj).level c U = (model c R h).level U j := rfl

lemma nonnegative (q : Probe) (ho : c.Opened U) : 0 ≤ q.level c U :=
  ((c.bundle q.α).compact (c.periodic_bundle ho q.α) q.hd).nonneg q.j

lemma row (q : Probe) (ho : c.Opened U) :
    ∃ α, (c.phaseTwist α).eigen U q.order ≤ q.level c U := by
  obtain ⟨i,hi⟩ := (c.bundle q.α).row (c.periodic_bundle ho q.α) q.hd q.hj
  exact ⟨q.α i,hi⟩

lemma wrap (q : Probe) (ho : c.Opened (c.repeatSet Y)) (hy : Body Y)
    (he : c.slit (c.repeatSet Y) 0 = Y) : q.level c (c.repeatSet Y) ≤ Dirichlet.eigen Y q.order := by
  have hh := (c.bundle q.α).reverse (c.periodic_bundle ho q.α) q.hd q.hj
  change q.level c (c.repeatSet Y) ≤ Dirichlet.Vector.level q.d (c.slit (c.repeatSet Y) 0) q.j at hh
  rwa [he,Dirichlet.Vector.repeated hy q.hd q.hj] at hh

end Probe

def InRange (V g : ℝ) (U : Region) (J : Set Probe) : Prop :=
  (∃ E F, 18 ≤ E ∧ E < F ∧ Budget V F c.P g ∧ ∀ q ∈ J, V*q.level c U ≤ E) ∨
  (∃ n : ℕ, 1 ≤ n ∧ Budget V (60*n) c.P g ∧ ∀ q ∈ J, q.j ≤ q.d*n)

lemma range_width (hr : InRange c V g U J) : 0 < g ∧ g ≤ c.P := by
  rcases hr with ⟨E,F,hE,he,hp,_⟩|⟨n,hn,hp,_⟩
  · exact ⟨hp.1,within c (hE.trans he.le) hp⟩
  · have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact ⟨hp.1,within c (by linarith only [hh]) hp⟩

lemma room_le (he : E ≤ F) : Quota.room E ≤ need F := by
  have hh : Footprint.quota E ≤ arcs F :=
    le_trans (Nat.floor_le_ceil (E/12)) (Nat.ceil_mono (div_le_div_of_nonneg_right he (by norm_num)))
  have hc := Family.Aperture.cost_pos
  unfold Quota.room need Footprint.allowance Family.Aperture.improved
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh)
    (by norm_num)) (by positivity)

lemma fit (hv : 0 < V) (he : E ≤ F) (hp : Budget V F c.P g) :
    Real.sqrt (V*Quota.room E) ≤ c.P := by
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (room_le he) hv.le)).trans ?_
  rw [Real.sqrt_mul hv.le]
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.1.le)).trans hp.2.le

theorem common (hu : Aperture.qualifies c V U) (hr : InRange c V g U J) (hx : Light U c.P g x) :
    ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square c.P ∧
      ∀ q ∈ J, V*Dirichlet.eigen Y q.order ≤ (V-land U g x/10)*q.level c U := by
  have hv : 0 < V := hu.2 ▸ hu.1.base.pos
  have hpos := (factor c hu.1 hu.2 hx).le
  rcases hr with ⟨E,F,hE,he,hp,hJ⟩|⟨n,hn,hp,hJ⟩
  · obtain ⟨Y,hy,ha,hs,h⟩ := packed c hu.1 hu.2 hE he hp hx
    refine ⟨Y,hy,ha,hs.trans (Endpoint.expand (fit c hv he.le hp)),?_⟩
    intro q hq
    obtain ⟨α,hα⟩ := q.row c hu.1
    have hh := h α q.order (Nat.succ_pos _) ((mul_le_mul_of_nonneg_left hα hv.le).trans (hJ q hq))
    exact hh.trans (mul_le_mul_of_nonneg_left hα hpos)
  · obtain ⟨Y,hy,ha,hs,h⟩ := initial c hu.1 hu.2 hn hp hx
    have he : TwoShapes.high n ≤ 60*n := by
      unfold TwoShapes.high
      linarith only [mul_le_mul_of_nonneg_right pi_sq.le (Nat.cast_nonneg (α := ℝ) n)]
    refine ⟨Y,hy,ha,hs.trans (Endpoint.expand (fit c hv he hp)),?_⟩
    intro q hq
    obtain ⟨α,hα⟩ := q.row c hu.1
    have hh := h α q.order (Nat.succ_pos _) ((Dirichlet.Vector.index_iff q.hd q.hj).mpr (hJ q hq))
    exact hh.trans (mul_le_mul_of_nonneg_left hα hpos)

theorem improve (hu : Aperture.qualifies c V U) (hr : InRange c V g U J)
    (hx : Light U c.P g x) :
    ∃ W, Aperture.qualifies c V W ∧ ∀ q ∈ J,
      0 < q.level c U ∧ q.level c W ≤ (1-land U g x/(10*V))*q.level c U := by
  have hv : 0 < V := hu.2 ▸ hu.1.base.pos
  obtain ⟨Y,hy,ha,hs,h⟩ := common c hu hr hx
  obtain ⟨ho,he,_⟩ := c.embed hy hs le_rfl
  refine ⟨_,⟨ho,by rwa [he]⟩,?_⟩
  intro q hq
  have h₀ : 0 < V*Dirichlet.eigen Y q.order := by
    rw [← ha]
    exact (Aperture.positive (show 1 ≤ q.order from Nat.succ_pos _)).trans_le
      (Aperture.lower hy (Nat.succ_pos _))
  have h₁ := h q hq
  refine ⟨pos_of_mul_pos_right (h₀.trans_le h₁) (factor c hu.1 hu.2 hx).le,
    (q.wrap c ho hy he).trans ?_⟩
  apply le_of_mul_le_mul_left _ hv
  rw [← mul_assoc,show V*(1-land U g x/(10*V)) = V-land U g x/10 by field_simp]
  exact h₁

end FlatContainers.Plane.Roll.Pareto
#print axioms FlatContainers.Plane.Roll.Pareto.Probe.operator_level
#print axioms FlatContainers.Plane.Roll.Pareto.common
#print axioms FlatContainers.Plane.Roll.Pareto.improve
