import Gpt.FlatDomainParetoObjectives

/-!
Insert a planar test from any fundamental strip, including one
whose cutting line differs from the original seam. The three
translated copies suffice to check the test graph in the two
standard adjacent periods.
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

def backward : H →L[ℂ] H := LinearMap.mkContinuous
    (move ℂ volume (-c.step) zero_lt_one) 1 fun v => by
  rw [one_mul]
  exact le_of_sq_le_sq (by simp [move_norm]) (norm_nonneg _)

lemma backward_ae (v : H) :
    ⇑(c.backward v) =ᵐ[volume] fun x => v (x+c.step) := by
  change ⇑(move ℂ volume (-c.step) zero_lt_one v) =ᵐ[volume] _
  simpa only [back,inv_one,one_smul,Function.comp_def,neg_neg] using
    move_ae (-c.step) zero_lt_one v

def spread : H →L[ℂ] H := c.tile + c.γ⁻¹ • c.backward

def fold : H →L[ℂ] H := (clip 0 c.P).comp c.spread

lemma spread_ae (v : H) :
    ⇑(c.spread v) =ᵐ[volume] fun x => v x + c.γ*v (x-c.step) + c.γ⁻¹*v (x+c.step) := by
  refine (Lp.coeFn_add (c.tile v) (c.γ⁻¹ • c.backward v)).trans ?_
  filter_upwards [Lp.coeFn_smul c.γ⁻¹ (c.backward v),c.backward_ae v,c.tile_ae v]
    with x hx ht hv
  simp only [Pi.add_apply,Pi.smul_apply,hx,ht,hv,smul_eq_mul]

lemma fold_clipped (v : H) : clip 0 c.P (c.fold v) = c.fold v := by
  apply clip_eq.mpr
  filter_upwards [clip_ae 0 c.P (c.spread v)] with x hx hh
  exact hx.trans (indicator_of_notMem hh _)

lemma spread_step (hb : b ∈ Icc 0 c.P) (hu : clip b (b+c.P) u = u) :
    ∀ᵐ x ∂volume, x ∈ band c.P (c.P+c.P) → c.spread u x = c.γ*c.spread u (x-c.step) := by
  have hh := clip_eq.mp hu
  have hp := (measurePreserving_add_right volume c.step).quasiMeasurePreserving.ae hh
  have ht := (measurePreserving_add_right volume (-c.step)).quasiMeasurePreserving
  have hn : ∀ᵐ x ∂volume, x-c.step-c.step ∉ band b (b+c.P) → u (x-c.step-c.step) = 0 := by
    simpa only [sub_eq_add_neg] using ht.ae (ht.ae hh)
  have he : ∀ᵐ x ∂volume, c.spread u (x-c.step) =
      u (x-c.step) + c.γ*u (x-c.step-c.step) + c.γ⁻¹*u (x-c.step+c.step) := by
    simpa only [sub_eq_add_neg] using ht.ae (c.spread_ae u)
  have hγ : c.γ ≠ 0 := norm_ne_zero_iff.mp (by rw [c.unit]; norm_num)
  filter_upwards [hp,hn,he,c.spread_ae u] with x hp' hn' he' hx h
  have h₁ : x+c.step ∉ band b (b+c.P) := fun h' =>
    (add_lt_add_left (hb.2.trans_lt h.1) c.P).not_ge h'.2
  have h₂ : x-c.step-c.step ∉ band b (b+c.P) := by
    intro h'
    have h₀ : b < x.1-c.P-c.P := h'.1
    have h₃ : x.1 ≤ c.P+c.P := h.2
    linarith only [h₀,h₃,hb.1]
  rw [hx,he',hp' h₁,hn' h₂,sub_add_cancel,mul_zero,mul_zero,add_zero,add_zero,
    mul_add,mul_inv_cancel_left₀ hγ,add_comm]

lemma fold_tiled (hb : b ∈ Icc 0 c.P) (hu : clip b (b+c.P) u = u) :
    c.tile (c.fold u) = clip 0 (c.P+c.P) (c.spread u) := by
  have ht := (measurePreserving_add_right volume (-c.step)).quasiMeasurePreserving
  have he : ∀ᵐ x ∂volume, c.fold u (x-c.step) =
      (band 0 c.P).indicator (⇑(c.spread u)) (x-c.step) := by
    simpa only [fold,ContinuousLinearMap.comp_apply,sub_eq_add_neg] using ht.ae (clip_ae 0 c.P (c.spread u))
  have hs : ∀ᵐ x ∂volume, c.fold u x = (band 0 c.P).indicator (⇑(c.spread u)) x :=
    clip_ae 0 c.P (c.spread u)
  apply Lp.ext
  filter_upwards [c.tile_ae (c.fold u),hs,he,c.spread_step hb hu,clip_ae 0 (c.P+c.P) (c.spread u)]
    with x hx hs' he' hh hz
  have hi : x-c.step ∈ band 0 c.P ↔ x ∈ band c.P (c.P+c.P) := by
    change 0 < x.1-c.P ∧ x.1-c.P ≤ c.P ↔ _
    rw [sub_pos,sub_le_iff_le_add]
    rfl
  rw [hx,hs',he',hz]
  by_cases h : x ∈ band 0 c.P
  · have hn := mt hi.mp ((disjoint_left.mp (band_disjoint _ _ _)) h)
    have h₀ : x ∈ band 0 (c.P+c.P) := ⟨h.1,h.2.trans (le_add_of_nonneg_right c.pos.le)⟩
    rw [indicator_of_mem h,indicator_of_notMem hn,indicator_of_mem h₀,mul_zero,add_zero]
  · rw [indicator_of_notMem h,zero_add]
    by_cases h' : x ∈ band c.P (c.P+c.P)
    · have h₀ : x ∈ band 0 (c.P+c.P) := ⟨c.pos.trans h'.1,h'.2⟩
      rw [indicator_of_mem (hi.mpr h'),indicator_of_mem h₀,hh h']
    · have h₀ : x ∉ band 0 (c.P+c.P) := by
        rw [band_add c.pos.le (le_add_of_nonneg_right c.pos.le)]
        exact fun h'' => h''.elim h h'
      rw [indicator_of_notMem (mt hi.mp h'),indicator_of_notMem h₀,mul_zero]

lemma unfold_fold (hb : b ∈ Icc 0 c.P) (hu : clip b (b+c.P) u = u) :
    c.chart b (c.fold u) = u := by
  have hh := clip_eq.mp hu
  have hp := (measurePreserving_add_right volume c.step).quasiMeasurePreserving.ae hh
  have hn : ∀ᵐ x ∂volume, x-c.step ∉ band b (b+c.P) → u (x-c.step) = 0 := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-c.step)).quasiMeasurePreserving.ae hh
  rw [chart,ContinuousLinearMap.comp_apply,c.fold_tiled hb hu]
  apply Lp.ext
  filter_upwards [clip_ae b (b+c.P) (clip 0 (c.P+c.P) (c.spread u)),
    clip_ae 0 (c.P+c.P) (c.spread u),c.spread_ae u,hh,hp,hn] with x hx hy hz hu' hp' hn'
  by_cases h : x ∈ band b (b+c.P)
  · have h' : x ∈ band 0 (c.P+c.P) :=
      ⟨hb.1.trans_lt h.1,h.2.trans (add_le_add_left hb.2 _)⟩
    have h₁ : x+c.step ∉ band b (b+c.P) := fun h'' =>
      (add_lt_add_left h.1 c.P).not_ge h''.2
    have h₂ : x-c.step ∉ band b (b+c.P) := fun h'' =>
      (sub_le_iff_le_add.mpr h.2).not_gt h''.1
    rw [hx,indicator_of_mem h,hy,indicator_of_mem h',hz,hp' h₁,hn' h₂,mul_zero,mul_zero,
      add_zero,add_zero]
  · rw [hx,indicator_of_notMem h,hu' h]

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.fold_tiled
#print axioms FlatContainers.Plane.Roll.Deck.unfold_fold
