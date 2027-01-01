import Gpt.FlatDomainPhaseMask

/-!
Opening two adjacent cells. Every identity is on the test closure,
and therefore needs no regularity of the boundary of the given set.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable (c : Deck)

lemma cut_translate {f : Point → ℝ} {C : ℝ} (h : Bound volume C f)
    (d : ℝ) (hf : ∀ x ∈ strip 0 c.P, f (x+c.step) = d - f x)
    {u : H} (hu : clip 0 c.P u = u) :
    h.mul ℂ (tau c.P u) = tau c.P (d • u - h.mul ℂ u) := by
  have hh : ∀ᵐ x ∂volume, (d • u - h.mul ℂ u : H) x = f (x+c.step) • u x := by
    filter_upwards [Lp.coeFn_sub (d • u) (h.mul ℂ u),Lp.coeFn_smul d u,h.act u,
      clip_eq.mp hu,band_ae 0 c.P] with x hx h₁ h₂ h₃ h₄
    simp only [hx,Pi.sub_apply,h₁,Pi.smul_apply,h₂]
    by_cases hz : x ∈ Roll.band 0 c.P
    · rw [hf x (h₄.mp hz),sub_smul]
    rw [h₃ hz,smul_zero,smul_zero,smul_zero,sub_zero]
  have hh' : ∀ᵐ x ∂volume, (d • u - h.mul ℂ u : H) (x-c.step) =
      f (x-c.step+c.step) • u (x-c.step) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-c.step)).quasiMeasurePreserving.ae hh
  apply Lp.ext
  filter_upwards [h.act (tau c.P u),c.translate_ae u,c.translate_ae (d • u - h.mul ℂ u),hh']
    with x h₀ h₁ h₂ h₃
  change _ = c.translate _ x
  change h.mul ℂ _ x = f x • c.translate u x at h₀
  rw [h₀,h₁,h₂,h₃,sub_add_cancel]

lemma shift_J {p : State} (hp : transfer (clip 0 c.P) p = p) :
    J c (transfer (tau c.P) p) = transfer (tau c.P) (p-J c p) := by
  obtain ⟨hu,hg⟩ := transfer_clip.mp hp
  have h {u : H} (hh : clip 0 c.P u = u) : (mask_le c).mul ℂ (tau c.P u) =
      tau c.P (u - (mask_le c).mul ℂ u) := by
    simpa only [one_smul] using cut_translate c (mask_le c) 1
      (fun _ hx => mask_step c hx) hh
  refine Prod.ext (h hu) (PiLp.ext fun i => ?_)
  have hd := cut_translate c (mask_D c i) 0 (fun x hx => by
    rw [mask_deriv_step c hx,zero_sub]) hu
  rw [zero_smul,zero_sub] at hd
  change (mask_le c).mul ℂ (tau c.P (p.2 i)) + (mask_D c i).mul ℂ (tau c.P p.1) =
    tau c.P (p.2 i - ((mask_le c).mul ℂ (p.2 i) + (mask_D c i).mul ℂ p.1))
  rw [h (hg i),hd,← map_add]
  congr 1
  abel

lemma J_tile (a : UnitPhase) {p : State} (hp : transfer (clip 0 c.P) p = p) :
    J c (transfer (c.phaseTwist a).tile p) =
      J c p + a.val • transfer (tau c.P) (p-J c p) := by
  rw [← shift_J c hp]
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · change (mask_le c).mul ℂ (p.1 + a.val • tau c.P p.1) =
      (mask_le c).mul ℂ p.1 + a.val • (mask_le c).mul ℂ (tau c.P p.1)
    rw [map_add,map_smul]
  · change (mask_le c).mul ℂ (p.2 i + a.val • tau c.P (p.2 i)) +
        (mask_D c i).mul ℂ (p.1 + a.val • tau c.P p.1) =
      (mask_le c).mul ℂ (p.2 i) + (mask_D c i).mul ℂ p.1 +
        a.val • ((mask_le c).mul ℂ (tau c.P (p.2 i)) + (mask_D c i).mul ℂ (tau c.P p.1))
    rw [map_add,map_smul,map_add,map_smul,smul_add,add_add_add_comm]

variable {U : Region}

theorem patch (a : UnitPhase) (hp : c.Periodic U) {p : State}
    (ht : p ∈ (c.phaseTwist a).closed U) :
    J c p + a.val • transfer (tau c.P) (p-J c p) ∈ Sob.graph ℂ volume axes (cut c 2 U) := by
  have he : transfer (clip 0 c.P) p = p := transfer_clip.mpr ((c.phaseTwist a).inside ht)
  rw [← J_tile c a he]
  apply closure_minimal (s := ((c.phaseTwist a).tests U : Set State))
    (t := (J c ∘ transfer (c.phaseTwist a).tile) ⁻¹'
      (Sob.graph ℂ volume axes (cut c 2 U) : Set State)) ?_
    ((Sob.test ℂ volume axes (cut c 2 U)).isClosed_topologicalClosure.preimage
      ((J_cont c).comp (transfer (c.phaseTwist a).tile).continuous)) ht
  rintro x ⟨_,y,hy,hxy⟩
  have hm : U ∩ tsupport (mask c) ⊆ cut c 2 U := by
    rw [cut,Nat.cast_ofNat,two_mul]
    exact inter_subset_inter_right _ (mask_support c)
  have hj : J c y ∈ Sob.graph ℂ volume axes (cut c 2 U) :=
    Sob.test_le ((mask_le c).test_lift (mask_D c) (mask_smooth c) hm hy)
  have hi := cut_inside c hp (by decide : 0 < 2) hj
  rw [Nat.cast_ofNat,two_mul] at hi
  change transfer (c.phaseTwist a).tile x = transfer (clip 0 (c.P+c.P)) y at hxy
  change J c (transfer (c.phaseTwist a).tile x) ∈ Sob.graph ℂ volume axes (cut c 2 U)
  rw [hxy,show J c (transfer (clip 0 (c.P+c.P)) y) =
    transfer (clip 0 (c.P+c.P)) (J c y) from (Deck.commute_clip _ _ _ _ _).symm,hi]
  exact hj

end FlatContainers.Phase.Cells
