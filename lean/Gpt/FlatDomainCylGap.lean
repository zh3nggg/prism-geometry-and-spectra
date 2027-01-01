import Gpt.FlatDomainCylFK
import Gpt.FlatDomainSobRestrict
import Gpt.FlatDomainCylDomain

/-!
When a whole fibre is absent the scissors are exact. No perturbation
of the form vectors is required, even for a missing seam accumulated
from both sides by the domain.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
open Sob.Summand
variable (c : Deck) {U : Region} {b : ℝ} {p q : State}

lemma mask_eq (ho : IsOpen U) (v : H) (hv : ∀ᵐ x ∂volume, x ∉ U → v x = 0) :
    clip b (b+c.P) v = (coefficient (c.slit_open ho b)).mul ℂ v := by
  apply Lp.ext
  filter_upwards [clip_ae b (b+c.P) v,(coefficient (c.slit_open ho b)).act v,
    band_ae b (b+c.P),hv] with x hx hy he hh
  rw [hx,hy]
  by_cases hu : x ∈ U
  · by_cases hi : x ∈ band b (b+c.P)
    · simp [mask,hi,slit,hu,he.mp hi]
    · simp [mask,hi,slit,hu,mt he.mpr hi]
  · simp [mask,hh hu]

lemma gap_test (ho : c.Opened U) (hz : ∀ y, (b,y) ∉ U) (hq : q ∈ Sob.test ℂ volume axes U) :
    transfer (clip b (b+c.P)) q ∈ Sob.test ℂ volume axes (c.slit U b) := by
  let V := {x : Point | x.1 < b} ∪ {x : Point | b+c.P < x.1}
  have hv : IsOpen V := (isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt continuous_const continuous_fst)
  have hd : Disjoint (c.slit U b) V := by
    refine disjoint_left.mpr fun x hx h => ?_
    exact h.elim hx.2.1.not_gt hx.2.2.not_gt
  have hs : U ⊆ c.slit U b ∪ V := by
    rintro ⟨x,y⟩ hxy
    by_cases h : x < b ∨ b+c.P < x
    · exact Or.inr h
    · push Not at h
      have hh : x ≠ b := fun he => hz y (he ▸ hxy)
      have hh' : x ≠ b+c.P := by
        intro he
        apply hz y
        apply (ho.per (b,y)).mp
        simpa [step,← he] using hxy
      exact Or.inl ⟨hxy,lt_of_le_of_ne h.1 hh.symm,lt_of_le_of_ne h.2 hh'⟩
  have ht := test_project (c.slit_open ho.opens b) hv hd (Sob.test_mono hs hq)
  suffices transfer (clip b (b+c.P)) q =
      (coefficient (c.slit_open ho.opens b)).lift (ψ := fun _ _ => 0)
        (fun _ => zero_scalar) q from this.symm ▸ ht
  obtain ⟨w,_,_,hw,h₁,h₂⟩ := hq
  refine Prod.ext (c.mask_eq ho.opens _ ?_) (PiLp.ext ?_)
  · filter_upwards [h₁] with x hx hn
    exact hx.trans (image_eq_zero_of_notMem_tsupport (fun h => hn (hw h)))
  · intro i
    change clip b (b+c.P) (q.2 i) = (coefficient (c.slit_open ho.opens b)).mul ℂ (q.2 i) +
      zero_scalar.mul ℂ q.1
    rw [Summand.zero_apply,add_zero]
    apply c.mask_eq ho.opens
    filter_upwards [h₂ i] with x hx hn
    exact hx.trans (image_eq_zero_of_notMem_tsupport fun h =>
      hn (hw (tsupport_fderiv_apply_subset ℝ _ h)))

lemma gap_graph (ho : c.Opened U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U)
    (hp : p ∈ c.closed U) :
    transfer (c.chart b) p ∈ Sob.graph ℂ volume axes (c.slit U b) := by
  refine closure_minimal (s := (c.tests U : Set State))
    (t := transfer (c.chart b) ⁻¹' (Sob.graph ℂ volume axes (c.slit U b) : Set State)) ?_
      ((Sob.test ℂ volume axes (c.slit U b)).isClosed_topologicalClosure.preimage
        (transfer _).continuous) hp
  rintro r ⟨_,q,hq,he⟩
  change transfer (clip b (b+c.P)) (transfer c.tile r) ∈ Sob.graph ℂ volume axes (c.slit U b)
  rw [he,subrange q hb]
  exact Sob.test_le (c.gap_test ho hz hq)

def open_gap (ho : c.Opened U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U) :
    c.space U →ₗ[ℂ] Domain (c.slit U b) :=
  ((c.chart b).toLinearMap.comp (c.space U).subtype).codRestrict _
    fun u => Weight.allowed (c.gap_graph ho hb hz (c.grad_mem u))

lemma gap_energy (ho : c.Opened U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U)
    (u : c.space U) :
    ‖G (c.slit U b) (c.open_gap ho hb hz u)‖^2 = ‖c.grad U u‖^2 := by
  have he : G (c.slit U b) (c.open_gap ho hb hz u) =
      (transfer (c.chart b) (u.val,c.grad U u)).2 :=
    Weight.grad_allowed (c.gap_graph ho hb hz (c.grad_mem u))
  rw [he,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => c.chart_sq ((c.inside (c.grad_mem u)).2 i) hb

theorem gap_bound (ho : c.Opened U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U) (j : ℕ) :
    Dirichlet.eigen (c.slit U b) j ≤ c.eigen U j := by
  apply le_csInf (c.trials ho.per ho.base j)
  rintro a ⟨ha,R,hr,he⟩
  change Coeff j →ₗ[ℂ] c.space U at R
  have hh (u : c.space U) : ‖c.open_gap ho hb hz u‖^2 = ‖u‖^2 :=
    c.chart_sq (c.inside (c.grad_mem u)).1 hb
  apply (Dirichlet.form (c.slit U b)).minmax
  refine ⟨ha,(c.open_gap ho hb hz).comp R,?_,?_⟩
  · intro x y heq
    have hg := hh (R x - R y)
    change c.open_gap ho hb hz (R x) = c.open_gap ho hb hz (R y) at heq
    rw [map_sub,heq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hg
    exact hr (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hg.symm)))
  · intro x
    change ‖G (c.slit U b) (c.open_gap ho hb hz (R x))‖^2 ≤
      a * ‖c.open_gap ho hb hz (R x)‖^2
    rw [c.gap_energy,hh]
    exact he x

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.gap_bound
end


/-!
Rescale the period and domain together, preserving the unitary phase.
The pullback on both Euclidean components of a test extends to the
graph closure, so the inequality holds at every min-max index.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable (c : Deck) {U : Region} {s : ℝ} (hs : 0 < s) {p : State}

def stretch : Deck where
  P := s * c.P
  pos := mul_pos hs c.pos
  γ := c.γ
  unit := c.unit

lemma slit_scale (U : Region) :
    (c.stretch hs).slit (s • U) 0 = s • c.slit U 0 := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hh⟩
    change s*y.1 ∈ Ioo 0 (0+s*c.P) at hh
    rw [zero_add] at hh
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    change y.1 ∈ Ioo 0 (0+c.P)
    rw [zero_add]
    exact ⟨pos_of_mul_pos_right hh.1 hs.le,lt_of_mul_lt_mul_left hh.2 hs.le⟩
  · rintro ⟨y,⟨hy,hh⟩,rfl⟩
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    change y.1 ∈ Ioo 0 (0+c.P) at hh
    change s*y.1 ∈ Ioo 0 (0+s*c.P)
    rw [zero_add] at hh ⊢
    exact ⟨mul_pos hs hh.1,mul_lt_mul_of_pos_left hh.2 hs⟩

lemma stretch_per (h : c.Periodic U) : (c.stretch hs).Periodic (s • U) := by
  have he : (c.stretch hs).step = s • c.step := by simp [step,stretch,Prod.smul_mk]
  intro x
  have hm (z : Point) : z ∈ s • U ↔ s⁻¹ • z ∈ U := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [inv_smul_smul₀ hs.ne']
    · intro hz
      exact ⟨_,hz,smul_inv_smul₀ hs.ne' _⟩
  rw [hm,hm,he,smul_add,inv_smul_smul₀ hs.ne',h]

lemma stretch_open (ho : c.Opened U) : (c.stretch hs).Opened (s • U) := by
  refine ⟨ho.opens.smul₀ hs.ne',c.stretch_per hs ho.per,?_⟩
  rw [c.slit_scale hs]
  exact ho.base.scale hs

def dilate (hs : 0 < s) := move ℂ (volume : Measure Point) (0 : Point) hs

lemma dilate_ae (v : H) :
    ⇑(dilate hs v) =ᵐ[volume] fun x => v (s⁻¹ • x) := by
  simpa only [dilate,back,Function.comp_def,neg_zero,add_zero] using move_ae 0 hs v

lemma tile_scale (v : H) :
    (c.stretch hs).tile (dilate hs v) = dilate hs (c.tile v) := by
  have h : ∀ᵐ x ∂volume,
      c.tile v (s⁻¹ • x) = v (s⁻¹ • x) + c.γ*v (s⁻¹ • x-c.step) :=
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hs.ne')).ae (c.tile_ae v)
  have ht : ∀ᵐ x ∂volume, dilate hs v (x-(c.stretch hs).step) =
      v (s⁻¹ • (x-(c.stretch hs).step)) := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume
      (-(c.stretch hs).step)).quasiMeasurePreserving.ae (dilate_ae hs v)
  have he : (c.stretch hs).step = s • c.step := by simp [step,stretch,Prod.smul_mk]
  apply Lp.ext
  filter_upwards [(c.stretch hs).tile_ae (dilate hs v),dilate_ae hs (c.tile v),dilate_ae hs v,
    h,ht] with x hx hy hz hu hv
  rw [hx,hy,hz,hu,hv,he,smul_sub,inv_smul_smul₀ hs.ne']
  rfl

lemma clip_scale (r : ℝ) (v : H) :
    clip 0 (s*r) (dilate hs v) = dilate hs (clip 0 r v) := by
  have h : ∀ᵐ x ∂volume, clip 0 r v (s⁻¹ • x) = (band 0 r).indicator (⇑v) (s⁻¹ • x) :=
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hs.ne')).ae (clip_ae 0 r v)
  apply Lp.ext
  filter_upwards [clip_ae 0 (s*r) (dilate hs v),dilate_ae hs (clip 0 r v),dilate_ae hs v,h]
    with x hx hy hz hu
  have he : s⁻¹ • x ∈ band 0 r ↔ x ∈ band 0 (s*r) := by
    change (0 < s⁻¹*x.1 ∧ s⁻¹*x.1 ≤ r) ↔ _
    rw [inv_mul_le_iff₀ hs,mul_pos_iff_of_pos_left (inv_pos.mpr hs)]
    rfl
  by_cases hh : x ∈ band 0 (s*r)
  · rw [hx,hy,hu,indicator_of_mem hh,indicator_of_mem (he.mpr hh),hz]
  · rw [hx,hy,hu,indicator_of_notMem hh,indicator_of_notMem (mt he.mp hh)]

lemma transfer_scale {A B : H →L[ℂ] H} (he : ∀ v, A (dilate hs v) = dilate hs (B v))
    (p : State) :
    transfer A (both 0 hs p) = both 0 hs (transfer B p) := by
  refine Prod.ext (he _) (PiLp.ext ?_)
  intro i
  change A (s⁻¹ • dilate hs (p.2 i)) = s⁻¹ • dilate hs (B (p.2 i))
  exact ((A.restrictScalars ℝ).map_smul (s⁻¹) _).trans
    (congrArg (fun u : H => s⁻¹ • u) (he _))

lemma test_scale (hp : p ∈ c.tests U) :
    both 0 hs p ∈ (c.stretch hs).tests (s • U) := by
  obtain ⟨h,q,hq,he⟩ := hp
  have ht := both_test (0 : Point) hs hq
  rw [zero_vadd] at ht
  refine ⟨?_,_,ht,?_⟩
  · change transfer (clip 0 (s*c.P)) (both 0 hs p) = _
    rw [transfer_scale hs (clip_scale hs c.P),h]
  · change transfer (c.stretch hs).tile (both 0 hs p) =
      transfer (clip 0 (s*c.P+s*c.P)) (both 0 hs q)
    rw [transfer_scale hs (c.tile_scale hs),he,← mul_add,transfer_scale hs (clip_scale hs _)]

lemma closed_scale (hp : p ∈ c.closed U) :
    both 0 hs p ∈ (c.stretch hs).closed (s • U) :=
  closure_minimal (s := (c.tests U : Set State))
    (t := both 0 hs ⁻¹' ((c.stretch hs).closed (s • U) : Set State))
    (fun _ h => (c.stretch hs).includes (c.test_scale hs h))
    (((c.stretch hs).tests (s • U)).isClosed_topologicalClosure.preimage
      (both_continuous _ _)) hp

def carry (U : Region) : c.space U →ₗ[ℂ] (c.stretch hs).space (s • U) :=
  ((dilate hs).comp (c.space U).subtype).codRestrict _ fun u =>
    dom_iff.mpr ⟨(both 0 hs (u.val,c.grad U u)).2,c.closed_scale hs (c.grad_mem u)⟩

lemma mass_scale (u : c.space U) : ‖c.carry hs U u‖^2 = s^2*‖u‖^2 := by
  change ‖move ℂ volume (0 : Point) hs u.val‖^2 = s^2*‖u.val‖^2
  rw [move_norm]
  simp [Point,Module.finrank_prod]

lemma energy_scale (u : c.space U) :
    ‖(c.stretch hs).grad (s • U) (c.carry hs U u)‖^2 = ‖c.grad U u‖^2 := by
  have he : (c.stretch hs).grad (s • U) (c.carry hs U u) =
      (both 0 hs (u.val,c.grad U u)).2 :=
    (c.stretch hs).grad_eq (c.closed_scale hs (c.grad_mem u))
  rw [he,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖s⁻¹ • move ℂ volume (0 : Point) hs (c.grad U u i)‖^2 = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,move_norm]
  simp only [Point,Module.finrank_prod,Module.finrank_self,one_add_one_eq_two]
  rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ hs.ne',one_pow,one_mul]

theorem scale (ho : c.Opened U) (j : ℕ) :
    s^2 * (c.stretch hs).eigen (s • U) j ≤ c.eigen U j := by
  apply le_csInf (c.trials ho.per ho.base j)
  rintro a ⟨ha,R,hr,he⟩
  change Coeff j →ₗ[ℂ] c.space U at R
  rw [mul_comm,← le_div_iff₀ (sq_pos_of_pos hs)]
  apply ((c.stretch hs).form (s • U)).minmax
  refine ⟨div_nonneg ha (sq_nonneg _),(c.carry hs U).comp R,?_,?_⟩
  · intro x y heq
    exact hr (Subtype.ext (move_inj (𝕜 := ℂ) (μ := volume) 0 hs
      (congrArg (fun z : (c.stretch hs).space (s • U) => z.val) heq)))
  · intro x
    change ‖(c.stretch hs).grad (s • U) (c.carry hs U (R x))‖^2 ≤
      a/s^2 * ‖c.carry hs U (R x)‖^2
    rw [c.mass_scale,c.energy_scale,← mul_assoc,div_mul_cancel₀ _ (sq_pos_of_pos hs).ne']
    exact he x

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.scale
end


/-!
Repeat a competitor of width at most one period on the cover.
The open strip maps injectively, including at the endpoint width.
Ordinary compact tests lift by the same phase in the adjacent period.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck

variable (c : Deck) {Y : Region} {L : ℝ}

def repeatSet (Y : Region) : Region := ⋃ k : ℤ, ((k:ℝ)*c.P,(0:ℝ)) +ᵥ Y

lemma repeat_open (hy : IsOpen Y) : IsOpen (c.repeatSet Y) :=
  isOpen_iUnion fun k : ℤ => hy.vadd ((k:ℝ)*c.P,(0:ℝ))

lemma repeat_per (Y : Region) : c.Periodic (c.repeatSet Y) := by
  intro x
  simp only [repeatSet,mem_iUnion]
  constructor
  · rintro ⟨k,y,hy,he⟩
    refine ⟨k-1,y,hy,?_⟩
    change ((k:ℝ)*c.P,0) + y = x + c.step at he
    change (((k-1:ℤ):ℝ)*c.P,0) + y = x
    have hh := congrArg Prod.fst he
    have hk := congrArg Prod.snd he
    simp only [Prod.fst_add,Prod.snd_add,step] at hh hk
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Int.cast_sub,Int.cast_one] <;> linarith
  · rintro ⟨k,y,hy,he⟩
    refine ⟨k+1,y,hy,?_⟩
    change ((k:ℝ)*c.P,0) + y = x at he
    change (((k+1:ℤ):ℝ)*c.P,0) + y = x + c.step
    rw [← he]
    ext <;> simp [step]
    ring

lemma repeat_slit (hs : Y ⊆ square L) (hl : L ≤ c.P) :
    c.slit (c.repeatSet Y) 0 = Y := by
  have hh (y : Point) (hy : y ∈ Y) : y.1 ∈ Ioo 0 c.P :=
    ⟨(hs hy).1.1,(hs hy).1.2.trans_le hl⟩
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨k,y,hy,he⟩ := mem_iUnion.mp hx
    change ((k:ℝ)*c.P,0) + y = x at he
    have he' : (k:ℝ)*c.P+y.1 = x.1 := congrArg Prod.fst he
    have hi := hh y hy
    change x.1 ∈ Ioo 0 (0+c.P) at hx'
    rw [zero_add] at hx'
    have hz : k = 0 := by
      rcases lt_trichotomy k 0 with hk|hk|hk
      · have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        linarith only [mul_le_mul_of_nonneg_right hk' c.pos.le,he',hi.2,hx'.1]
      · exact hk
      · have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        linarith only [mul_le_mul_of_nonneg_right hk' c.pos.le,he',hi.1,hx'.2]
    subst k
    have he'' : y = x := by
      simpa [show ((0:ℝ),(0:ℝ)) = (0:Point) from rfl] using he
    rwa [← he'']
  · intro hx
    refine ⟨mem_iUnion.mpr ⟨(0:ℤ),x,hx,?_⟩,?_⟩
    · simp
    · change x.1 ∈ Ioo 0 (0+c.P)
      rw [zero_add]
      exact hh x hx

theorem embed (hy : Body Y) (hs : Y ⊆ square L) (hl : L ≤ c.P) :
    c.Opened (c.repeatSet Y) ∧ c.slit (c.repeatSet Y) 0 = Y ∧
      ∀ j, c.eigen (c.repeatSet Y) j ≤ Dirichlet.eigen Y j := by
  have he := c.repeat_slit hs hl
  have hh : Body (c.slit (c.repeatSet Y) 0) := he.symm ▸ hy
  exact ⟨⟨c.repeat_open hy.opens,c.repeat_per _,hh⟩,he,fun j =>
    (c.reverse (c.repeat_per _) hh j).trans_eq (congrArg (fun V => Dirichlet.eigen V j) he)⟩

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.embed
