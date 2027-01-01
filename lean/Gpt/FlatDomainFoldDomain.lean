import Gpt.FlatDomainFoldGlue

/-!
The folding map preserves both quadratic forms. At a missing fibre
it is onto the whole cylindrical domain, with inverse given by the
shifted chart. This gives a linear isometric equivalence of the
actual Sobolev form domains.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable (c : Deck) {b : ℝ} {u : H} {U : Region} {p : State}

lemma spread_test (hp : p ∈ Sob.test ℂ volume axes U) (hu : c.Periodic U) :
    transfer c.spread p ∈ Sob.test ℂ volume axes U := by
  have ht := both_test (-c.step) zero_lt_one hp
  have hs : (-c.step) +ᵥ ((1:ℝ) • U) ⊆ U := by
    rw [one_smul]
    rintro _ ⟨x,hx,rfl⟩
    change -c.step + x ∈ U
    apply (hu _).mp
    rwa [add_comm (-c.step) x,add_assoc,neg_add_cancel,add_zero]
  have he : transfer c.spread p = transfer c.tile p + c.γ⁻¹ • both (-c.step) zero_lt_one p := by
    refine Prod.ext rfl (PiLp.ext ?_)
    intro i
    change c.tile (p.2 i) + c.γ⁻¹ • c.backward (p.2 i) =
      c.tile (p.2 i) + c.γ⁻¹ • ((1:ℝ)⁻¹ • move ℂ volume (-c.step) zero_lt_one (p.2 i))
    rw [inv_one,one_smul]
    rfl
  rw [he]
  exact (Sob.test ℂ volume axes U).add_mem (c.tile_test hp hu)
    ((Sob.test ℂ volume axes U).smul_mem _ (Sob.test_mono hs ht))

lemma slit_clip (hp : p ∈ Sob.test ℂ volume axes (c.slit U b)) :
    transfer (clip b (b+c.P)) p = p := by
  obtain ⟨f,_,_,hs,hv,hg⟩ := hp
  have hi : tsupport f ⊆ band b (b+c.P) := fun _ h => Ioo_subset_Ioc_self (hs h).2
  refine transfer_clip.mpr ⟨clip_eq.mpr ?_,fun i => clip_eq.mpr ?_⟩
  · filter_upwards [hv] with x hx ho
    exact hx.trans (image_eq_zero_of_notMem_tsupport (fun h => ho (hi h)))
  · filter_upwards [hg i] with x hx ho
    exact hx.trans (image_eq_zero_of_notMem_tsupport (fun h =>
      ho (hi (tsupport_fderiv_apply_subset ℝ _ h))))

lemma fold_test (hu : c.Periodic U) (hb : b ∈ Icc 0 c.P)
    (hp : p ∈ Sob.test ℂ volume axes (c.slit U b)) :
    transfer c.fold p ∈ c.tests U := by
  have h := transfer_clip.mp (c.slit_clip hp)
  refine ⟨transfer_clip.mpr ⟨c.fold_clipped _,fun i => c.fold_clipped _⟩,
    _,c.spread_test (Sob.test_mono inter_subset_left hp) hu,?_⟩
  exact Prod.ext (c.fold_tiled hb h.1) (PiLp.ext fun i => c.fold_tiled hb (h.2 i))

lemma fold_graph (hu : c.Periodic U) (hb : b ∈ Icc 0 c.P)
    (hp : p ∈ Sob.graph ℂ volume axes (c.slit U b)) :
    transfer c.fold p ∈ c.closed U := by
  exact closure_minimal (s := (Sob.test ℂ volume axes (c.slit U b) : Set State))
    (t := transfer c.fold ⁻¹' (c.closed U : Set State))
    (fun _ h => c.includes (c.fold_test hu hb h))
    ((c.tests U).isClosed_topologicalClosure.preimage (transfer _).continuous) hp

lemma slit_inside (hp : p ∈ Sob.graph ℂ volume axes (c.slit U b)) :
    clip b (b+c.P) p.1 = p.1 ∧ ∀ i, clip b (b+c.P) (p.2 i) = p.2 i := by
  apply transfer_clip.mp
  exact closure_minimal (s := (Sob.test ℂ volume axes (c.slit U b) : Set State))
    (t := {x | transfer (clip b (b+c.P)) x = x}) (fun _ h => c.slit_clip h)
    (isClosed_eq (transfer _).continuous continuous_id') hp

lemma fold_mem (hu : c.Periodic U) (hb : b ∈ Icc 0 c.P) (v : Domain (c.slit U b)) :
    c.fold v.val ∈ c.space U := by
  have hh := c.fold_graph (p := (v.val,G (c.slit U b) v)) hu hb (Sob.grad_mem v)
  exact dom_iff.mpr ⟨(transfer c.fold (v.val,G (c.slit U b) v)).2,hh⟩

def insert (hu : c.Periodic U) (hb : b ∈ Icc 0 c.P) :
    Domain (c.slit U b) →ₗ[ℂ] c.space U :=
  (c.fold.toLinearMap.comp (Domain (c.slit U b)).subtype).codRestrict _ (c.fold_mem hu hb)

lemma fold_sq (hb : b ∈ Icc 0 c.P) (hu : clip b (b+c.P) u = u) :
    ‖c.fold u‖^2 = ‖u‖^2 := by
  have hh := c.chart_sq (c.fold_clipped u) hb
  rwa [c.unfold_fold hb hu,eq_comm] at hh

lemma insert_mass (hu : c.Periodic U) (hb : b ∈ Icc 0 c.P) (v : Domain (c.slit U b)) :
    ‖c.insert hu hb v‖^2 = ‖v‖^2 :=
  c.fold_sq hb (c.slit_inside (U := U) (b := b) (p := (v.val,G (c.slit U b) v)) (Sob.grad_mem v)).1

lemma insert_cost (hu : c.Periodic U) (hb : b ∈ Icc 0 c.P) (v : Domain (c.slit U b)) :
    ‖c.grad U (c.insert hu hb v)‖^2 = ‖G (c.slit U b) v‖^2 := by
  have he : c.grad U (c.insert hu hb v) = (transfer c.fold (v.val,G (c.slit U b) v)).2 :=
    c.grad_eq (c.fold_graph (p := (v.val,G (c.slit U b) v)) hu hb (Sob.grad_mem v))
  rw [he,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => c.fold_sq hb ((c.slit_inside (U := U) (b := b) (p := (v.val,G (c.slit U b) v)) (Sob.grad_mem v)).2 i)

lemma left_inverse (ho : c.Opened U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U)
    (v : Domain (c.slit U b)) :
    c.open_gap ho hb hz (c.insert ho.per hb v) = v :=
  Subtype.ext (c.unfold_fold hb (c.slit_inside (U := U) (b := b) (p := (v.val,G (c.slit U b) v)) (Sob.grad_mem v)).1)

lemma gap_inj (ho : c.Opened U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U) :
    Function.Injective (c.open_gap ho hb hz) := by
  intro u v he
  have h : ‖c.open_gap ho hb hz (u-v)‖^2 = ‖u-v‖^2 :=
    c.chart_sq (c.inside (c.grad_mem (u-v))).1 hb
  rw [map_sub,he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))

def equivalence (ho : c.Opened U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U) :
    Domain (c.slit U b) ≃ₗᵢ[ℂ] c.space U where
  toLinearEquiv := LinearEquiv.ofLinearMap (c.insert ho.per hb) (c.open_gap ho hb hz)
    (LinearMap.ext fun v => c.gap_inj ho hb hz (c.left_inverse ho hb hz (c.open_gap ho hb hz v)))
    (LinearMap.ext fun v => c.left_inverse ho hb hz v)
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (c.insert_mass ho.per hb v)

theorem equivalence_energy (ho : c.Opened U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U)
    (v : Domain (c.slit U b)) :
    ‖c.grad U (c.equivalence ho hb hz v)‖^2 = ‖G (c.slit U b) v‖^2 :=
  c.insert_cost ho.per hb v

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.insert_mass
#print axioms FlatContainers.Plane.Roll.Deck.insert_cost
#print axioms FlatContainers.Plane.Roll.Deck.equivalence_energy
