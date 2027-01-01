import Gpt.FlatDomainCylDomain
import Gpt.FlatDomainFKFirst
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Physical energy of periodic multiplication. Twisted and untwisted
slit outputs have identical energies. The two sine factors satisfy
the IMS bound with error at most π²/P² times the original mass.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable {c : Deck} {U V : Region} {b : ℝ}

namespace Weight

variable (f : Weight c)

def act (U : Region) : c.space U →ₗ[ℂ] c.space U :=
  (f.wave.toLinearMap.comp (c.space U).subtype).codRestrict _ fun u =>
    dom_iff.mpr ⟨_,f.preserves (c.grad_mem u)⟩

lemma product (u : c.space U) :
    c.grad U (f.act U u) = (f.lift (u.val,c.grad U u)).2 :=
  c.grad_eq (f.preserves (c.grad_mem u))

lemma rule (u : c.space U) (i : Fin 2) :
    c.grad U (f.act U u) i = f.wave (c.grad U u i) + f.slope i u.val :=
  congrArg (fun r : K => r i) (f.product u)

def price (u : H) := Sob.cost (fun i => D (axes i) f.w) u

lemma ims (u : c.space U) :
    ‖c.grad U (f.act U u)‖^2 =
      (⟪c.grad U u,c.grad U (f.act U (f.act U u))⟫_ℂ).re + f.price u.val := by
  change _ = RCLike.re ⟪c.grad U u,c.grad U (f.act U (f.act U u))⟫_ℂ + _
  rw [PiLp.norm_sq_eq_of_L2,PiLp.inner_apply,map_sum,price,
    cost_eq f.scheme.bounded_D,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [f.rule,f.rule,f.rule]
  exact f.scheme.bounded.polar (f.scheme.bounded_D i) _ _

lemma allowed {r : State} (h : r ∈ Sob.graph ℂ volume axes V) : r.1 ∈ Domain V :=
  dom_iff.mpr ⟨r.2,h⟩

lemma grad_allowed {r : State} (h : r ∈ Sob.graph ℂ volume axes V) :
    G V ⟨r.1,allowed h⟩ = r.2 :=
  Sob.grad_eq (u := ⟨r.1,allowed h⟩) (v := r.2) h

def out (hb : b ∈ Icc 0 c.P) (hz : ∀ y, f.w (b,y) = 0)
    (hv : c.slit U b ∩ {x | 0 < f.w x} ⊆ V) : c.space U →ₗ[ℂ] Domain V :=
  ((c.chart b).toLinearMap.comp ((c.space U).subtype.comp (f.act U))).codRestrict _
    fun u => allowed (f.opened hb hz hv (c.grad_mem u))

lemma out_norm (hb : b ∈ Icc 0 c.P) (hz : ∀ y, f.w (b,y) = 0)
    (hv : c.slit U b ∩ {x | 0 < f.w x} ⊆ V) (u : c.space U) :
    ‖(f.out hb hz hv u).val‖^2 = ‖f.wave u.val‖^2 :=
  c.chart_sq (c.inside (c.grad_mem (f.act U u))).1 hb

lemma out_grad (hb : b ∈ Icc 0 c.P) (hz : ∀ y, f.w (b,y) = 0)
    (hv : c.slit U b ∩ {x | 0 < f.w x} ⊆ V) (u : c.space U) :
    ‖G V (f.out hb hz hv u)‖^2 = ‖c.grad U (f.act U u)‖^2 := by
  have he : G V (f.out hb hz hv u) =
      (transfer (c.chart b) (f.lift (u.val,c.grad U u))).2 :=
    grad_allowed (f.opened hb hz hv (c.grad_mem u))
  rw [he,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [transfer_apply,← f.product]
  exact c.chart_sq ((c.inside (c.grad_mem (f.act U u))).2 i) hb

lemma int_price (u : H) :
    Integrable (fun x => (∑ i, D (axes i) f.w x ^ 2) * ‖u x‖^2) := by
  have hi (i : Fin 2) : Integrable (fun x => ‖f.slope i u x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  refine (integrable_finsetSum Finset.univ (fun i _ => hi i)).congr ?_
  filter_upwards [ae_all_iff.mpr (fun i => (f.scheme.bounded_D i).act u)] with x hx
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [slope,hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

end Weight

variable (c)

lemma sum_price (u : H) :
    c.left.price u + c.right.price u ≤ c.freq^2 * ‖u‖^2 := by
  rw [Weight.price,Weight.price,cost,cost,← integral_add (c.left.int_price u) (c.right.int_price u),
    wave_norm,← integral_const_mul]
  have hi : Integrable (fun x => ‖u x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  refine integral_mono ((c.left.int_price u).add (c.right.int_price u)) (hi.const_mul _) ?_
  intro x
  simp only [← add_mul]
  exact mul_le_mul_of_nonneg_right (c.sum_slope x) (sq_nonneg _)

lemma sum_twice (u : c.space U) :
    c.left.act U (c.left.act U u) + c.right.act U (c.right.act U u) = u :=
  Subtype.ext (c.split_wave u.val)

theorem sum_energy (u : c.space U) :
    ‖c.grad U (c.left.act U u)‖^2 + ‖c.grad U (c.right.act U u)‖^2 ≤
      ‖c.grad U u‖^2 + c.freq^2 * ‖u.val‖^2 := by
  rw [c.left.ims,c.right.ims,add_add_add_comm,← Complex.add_re,← inner_add_right,← map_add,
    c.sum_twice,show (⟪c.grad U u,c.grad U u⟫_ℂ).re = ‖c.grad U u‖^2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) (c.grad U u)]
  exact add_le_add le_rfl (c.sum_price u.val)

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.Weight.ims
#print axioms FlatContainers.Plane.Roll.Deck.Weight.out_grad
#print axioms FlatContainers.Plane.Roll.Deck.sum_energy
end


/-!
The planar lower bound in two shifted charts gives a quantitative
lower bound on every twisted cylinder level. The cost of the seams
is a single additive π²/P², independent of the phase and the level.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable (c : Deck) {U : Region} {j : ℕ} {a E b : ℝ}

structure Opened (U : Region) : Prop where
  opens : IsOpen U
  per : c.Periodic U
  base : Body (c.slit U 0)

lemma right_ok : c.P/2 ∈ Icc 0 c.P := ⟨half_pos c.pos |>.le,(half_lt_self c.pos).le⟩

lemma valid (hu : c.Opened U) (hb : b ∈ Icc 0 c.P) : Body (c.slit U b) := by
  refine ⟨⟨c.slit_open hu.opens b,?_⟩,?_⟩
  · rw [c.volume_slit hu.opens.measurableSet hu.per hb]
    exact hu.base.finite
  · by_contra hn
    have hz := c.area_slit hu.opens.measurableSet hu.per hb
    rw [not_nonempty_iff_eq_empty.mp hn,empty_area] at hz
    exact hu.base.pos.ne hz

lemma factor_bottom (hu : c.Opened U) (f : Weight c) (hb : b ∈ Icc 0 c.P)
    (hz : ∀ y, f.w (b,y) = 0) (u : c.space U) :
    18.15 * ‖f.wave u.val‖^2 ≤ area (c.slit U 0) * ‖c.grad U (f.act U u)‖^2 := by
  have hh := fk Dirichlet.first (c.valid hu hb).toRegular
    (f.out hb hz inter_subset_left u)
  rw [c.area_slit hu.opens.measurableSet hu.per hb,f.out_norm,f.out_grad] at hh
  exact hh

theorem form_bottom (hu : c.Opened U) (u : c.space U) :
    18.15*‖u.val‖^2 ≤ area (c.slit U 0) *
        (‖c.grad U u‖^2 + c.freq^2 * ‖u.val‖^2) := by
  have h := add_le_add (c.factor_bottom hu c.left ⟨le_rfl,c.pos.le⟩ c.left_zero u)
    (c.factor_bottom hu c.right c.right_ok c.right_zero u)
  rw [← mul_add,c.split_sq,← mul_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (c.sum_energy u) hu.base.pos.le)

theorem fk (hu : c.Opened U) (hj : 1 ≤ j) :
    18.15 ≤ area (c.slit U 0) * (c.eigen U j + (π/c.P)^2) := by
  rw [← div_le_iff₀' hu.base.pos,← sub_le_iff_le_add]
  apply le_csInf (c.trials hu.per hu.base j)
  rintro a ⟨_,R,hr,he⟩
  let : NeZero j := ⟨by omega⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : Coeff j)
  have hn : R x ≠ 0 := fun h => hx (hr (h.trans (map_zero R).symm))
  have hn' : 0 < ‖R x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hh := c.form_bottom hu (R x)
  rw [sub_le_iff_le_add,div_le_iff₀' hu.base.pos]
  apply le_of_mul_le_mul_right _ hn'
  rw [mul_assoc,add_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (he x) le_rfl) hu.base.pos.le)

theorem threshold (hu : c.Opened U) (hj : 1 ≤ j)
    (hE : 12 < E) (hp : 247*area (c.slit U 0)*E/396 ≤ c.P^2) :
    16 < area (c.slit U 0)*c.eigen U j := by
  have ha := hu.base.pos
  have hq : 6*area (c.slit U 0) ≤ c.P^2 := by
    linarith only [hp,ha,mul_lt_mul_of_pos_left hE ha]
  have hr : area (c.slit U 0)*(π/c.P)^2 ≤ 2 := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos c.pos)]
    have hi : π^2 ≤ 10 := by nlinarith only [Real.pi_pos,Real.pi_lt_d2]
    linarith only [ha,hq,mul_le_mul_of_nonneg_left hi ha.le]
  linarith only [c.fk hu hj,hr]

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.fk
#print axioms FlatContainers.Plane.Roll.Deck.threshold
end


/-!
Compactness on the cylinder from the two-slit decomposition. Neither
relative compactness of the domain nor boundary regularity is needed.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable (c : Deck) {U : Region}

def A (U : Region) : c.space U →ₗ[ℂ] Domain (c.slit U 0) :=
  c.left.out ⟨le_rfl,c.pos.le⟩ c.left_zero inter_subset_left

def B (U : Region) : c.space U →ₗ[ℂ] Domain (c.slit U (c.P/2)) :=
  c.right.out c.right_ok c.right_zero inter_subset_left

lemma partition_mass (u : c.space U) :
    ‖(c.A U u).val‖^2 + ‖(c.B U u).val‖^2 = ‖u.val‖^2 := by
  rw [A,B,Weight.out_norm,Weight.out_norm,c.split_sq]

lemma partition_energy (u : c.space U) :
    ‖G (c.slit U 0) (c.A U u)‖^2 + ‖G (c.slit U (c.P/2)) (c.B U u)‖^2 ≤
      ‖c.grad U u‖^2 + c.freq^2 * ‖u.val‖^2 := by
  rw [A,B,Weight.out_grad,Weight.out_grad]
  exact c.sum_energy u

lemma recover (u : ℕ → c.space U)
    (ha : CauchySeq (fun m => (c.A U (u m)).val))
    (hb : CauchySeq (fun m => (c.B U (u m)).val)) :
    CauchySeq (fun m => (u m).val) := by
  rw [Metric.cauchySeq_iff] at ha hb ⊢
  intro ε hε
  obtain ⟨M,hm⟩ := ha (ε/2) (half_pos hε)
  obtain ⟨N,hn⟩ := hb (ε/2) (half_pos hε)
  refine ⟨max M N,fun m h n k => ?_⟩
  have ha' := hm m ((le_max_left _ _).trans h) n ((le_max_left _ _).trans k)
  have hb' := hn m ((le_max_right _ _).trans h) n ((le_max_right _ _).trans k)
  rw [dist_eq_norm] at ha' hb' ⊢
  have he := c.partition_mass (u m - u n)
  rw [map_sub,map_sub,Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_sub] at he
  have hh : ‖(u m).val-(u n).val‖ ≤
      ‖(c.A U (u m)).val-(c.A U (u n)).val‖ + ‖(c.B U (u m)).val-(c.B U (u n)).val‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← he,add_sq]
    linarith only [mul_nonneg (norm_nonneg ((c.A U (u m)).val-(c.A U (u n)).val))
      (norm_nonneg ((c.B U (u m)).val-(c.B U (u n)).val))]
  linarith only [ha',hb',hh]

theorem rellich (hu : c.Opened U) (u : ℕ → c.space U) (C : ℝ)
    (h1 : ∀ m, ‖(u m).val‖ ≤ 1) (hg : ∀ m, ‖c.grad U (u m)‖^2 ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun m => (u (φ m)).val) := by
  have hm (n : ℕ) : ‖(c.A U (u n)).val‖^2 + ‖(c.B U (u n)).val‖^2 ≤ 1 := by
    rw [c.partition_mass]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h1 n) 2).trans_eq (one_pow _)
  have hq (n : ℕ) :
      ‖G (c.slit U 0) (c.A U (u n))‖^2 + ‖G (c.slit U (c.P/2)) (c.B U (u n))‖^2 ≤
        C + c.freq^2 := by
    refine (c.partition_energy (u n)).trans (add_le_add (hg n) ?_)
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((pow_le_pow_left₀ (norm_nonneg _) (h1 n) 2).trans_eq (one_pow _))
  obtain ⟨φ,hφ,ha⟩ := compactness _ hu.base (fun m => c.A U (u m)) (C+c.freq^2)
    (fun m => le_of_sq_le_sq (by
      rw [one_pow]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hm m)) zero_le_one)
    (fun m => (le_add_of_nonneg_right (sq_nonneg _)).trans (hq m))
  obtain ⟨ψ,hψ,hb⟩ := compactness _ (c.valid hu c.right_ok)
    (fun m => c.B U (u (φ m))) (C+c.freq^2)
    (fun m => le_of_sq_le_sq (by
      rw [one_pow]; exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hm (φ m))) zero_le_one)
    (fun m => (le_add_of_nonneg_left (sq_nonneg _)).trans (hq (φ m)))
  exact ⟨φ ∘ ψ,hφ.comp hψ,c.recover _ (ha.comp_tendsto hψ.tendsto_atTop) hb⟩

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.rellich
