import Gpt.FlatDomainCylChart

/-!
Test sections represented in the first strip. On two adjacent strips
they must admit a single smooth, compactly supported Euclidean extension
inside the periodic open set, including all their gradient coordinates.
The cylinder form is built by closing these test jets.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

abbrev State := H × K

def transfer (A : H →L[ℂ] H) : State →L[ℂ] State where
  toFun p := (A p.1, WithLp.toLp 2 fun i => A (p.2 i))
  map_add' p q := by
    refine Prod.ext (map_add A p.1 q.1) ?_
    exact PiLp.ext fun i => map_add A _ _
  map_smul' t p := by
    refine Prod.ext (map_smul A t p.1) ?_
    exact PiLp.ext fun i => map_smul A t _
  cont := by
    refine (A.continuous.comp continuous_fst).prodMk ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
    intro i
    exact A.continuous.comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)

lemma transfer_apply (A : H →L[ℂ] H) (p : State) (i : Fin 2) :
    (transfer A p).2 i = A (p.2 i) := rfl

lemma transfer_fst (A : H →L[ℂ] H) (p : State) :
    (transfer A p).1 = A p.1 := rfl

lemma transfer_clip {a b : ℝ} {p : State} :
    transfer (clip a b) p = p ↔ clip a b p.1 = p.1 ∧ ∀ i, clip a b (p.2 i) = p.2 i := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,fun i => congrArg (fun q : State => q.2 i) h⟩
  · rintro ⟨h,h'⟩
    exact Prod.ext h (PiLp.ext h')

namespace Deck
variable (c : Deck) {b : ℝ} {U : Region} {p q : State} {u : H}

def tests (U : Region) : Submodule ℂ State where
  carrier := {p | transfer (clip 0 c.P) p = p ∧ ∃ q ∈ Sob.test ℂ volume axes U,
    transfer c.tile p = transfer (clip 0 (c.P+c.P)) q}
  zero_mem' := ⟨map_zero _,0,(Sob.test ℂ volume axes U).zero_mem,
    (map_zero _).trans (map_zero _).symm⟩
  add_mem' := by
    rintro p r ⟨hp,q,hq,he⟩ ⟨hr,s,hs,hf⟩
    refine ⟨by rw [map_add,hp,hr],q+s,(Sob.test ℂ volume axes U).add_mem hq hs,?_⟩
    rw [map_add,he,hf,map_add]
  smul_mem' := by
    rintro t p ⟨hp,q,hq,he⟩
    refine ⟨by rw [map_smul,hp],t • q,(Sob.test ℂ volume axes U).smul_mem _ hq,?_⟩
    rw [map_smul,he,map_smul]

def closed (U : Region) := (c.tests U).topologicalClosure

lemma includes : c.tests U ≤ c.closed U := Submodule.le_topologicalClosure _

lemma inside (hp : p ∈ c.closed U) :
    clip 0 c.P p.1 = p.1 ∧ ∀ i, clip 0 c.P (p.2 i) = p.2 i := by
  apply transfer_clip.mp
  exact closure_minimal (s := (c.tests U : Set State))
    (t := {x | transfer (clip 0 c.P) x = x}) (fun _ hx => hx.1)
    (isClosed_eq (transfer _).continuous continuous_id') hp

lemma tile_clip (hu : clip 0 c.P u = u) :
    clip 0 (c.P+c.P) (c.tile u) = c.tile u := by
  have h := clip_eq.mp hu
  have h' : ∀ᵐ x ∂volume, x-c.step ∉ band 0 c.P → u (x-c.step) = 0 := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-c.step)).quasiMeasurePreserving.ae h
  apply clip_eq.mpr
  filter_upwards [c.tile_ae u,h,h'] with x hx ho ho' hy
  have h₁ : x ∉ band 0 c.P :=
    fun h => hy ⟨h.1,h.2.trans (le_add_of_nonneg_right c.pos.le)⟩
  have h₂ : x-c.step ∉ band 0 c.P := by
    intro h
    have hh : x.1-c.P ∈ Ioc 0 c.P := h
    exact hy ⟨c.pos.trans (sub_pos.mp hh.1),sub_le_iff_le_add.mp hh.2⟩
  rw [hx,ho h₁,ho' h₂,mul_zero,add_zero]

lemma tile_test (hp : p ∈ Sob.test ℂ volume axes U) (hu : c.Periodic U) :
    transfer c.tile p ∈ Sob.test ℂ volume axes U := by
  have ht := both_test c.step zero_lt_one hp
  have hs : c.step +ᵥ ((1:ℝ) • U) ⊆ U := by
    rw [one_smul]
    rintro _ ⟨x,hx,rfl⟩
    change c.step + x ∈ U
    rw [add_comm]
    exact (hu x).mpr hx
  have he : transfer c.tile p = p + c.γ • both c.step zero_lt_one p := by
    refine Prod.ext rfl (PiLp.ext ?_)
    intro i
    change p.2 i + c.γ • c.translate (p.2 i) =
      p.2 i + c.γ • ((1:ℝ)⁻¹ • move ℂ volume c.step zero_lt_one (p.2 i))
    rw [inv_one,one_smul]
    rfl
  rw [he]
  exact (Sob.test ℂ volume axes U).add_mem hp
    ((Sob.test ℂ volume axes U).smul_mem _ (Sob.test_mono hs ht))

lemma slit_test (hu : c.Periodic U) (hp : p ∈ Sob.test ℂ volume axes (c.slit U 0)) :
    p ∈ c.tests U := by
  have h : transfer (clip 0 c.P) p = p := by
    obtain ⟨f,_,_,hs,hv,hg⟩ := hp
    have hi : tsupport f ⊆ band 0 c.P := by
      intro x hx
      have hh := (hs hx).2
      rw [zero_add] at hh
      exact Ioo_subset_Ioc_self hh
    refine transfer_clip.mpr ⟨clip_eq.mpr ?_,fun i => clip_eq.mpr ?_⟩
    · filter_upwards [hv] with x hx ho
      exact hx.trans (image_eq_zero_of_notMem_tsupport (fun h => ho (hi h)))
    · filter_upwards [hg i] with x hx ho
      exact hx.trans (image_eq_zero_of_notMem_tsupport (fun h =>
        ho (hi (tsupport_fderiv_apply_subset ℝ _ h))))
  refine ⟨h,_,c.tile_test (Sob.test_mono inter_subset_left hp) hu,?_⟩
  have hh := transfer_clip.mp h
  symm
  apply transfer_clip.mpr
  simp only [transfer_apply,transfer_fst]
  exact ⟨c.tile_clip hh.1,fun i => c.tile_clip (hh.2 i)⟩

theorem slit_inclusion (hu : c.Periodic U) :
    Sob.graph ℂ volume axes (c.slit U 0) ≤ c.closed U :=
  closure_mono (fun _ h => c.slit_test hu h)

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.slit_inclusion
