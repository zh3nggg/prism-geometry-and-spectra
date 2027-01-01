import Gpt.FlatDomainPhaseGauge

/-!
Modulation sends one closed trace graph to the other. The square root of
each ordered energy level has Lipschitz constant one in frequency.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

theorem attained {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    {T : Form X Y} (h : T.CompactGraph) (j : ℕ) : T.level j ∈ T.admissible j := by
  obtain ⟨b,_⟩ := h.resolved j
  refine ⟨h.nonneg _,b.B,?_,?_⟩
  · intro x y he
    exact b.basis.injective (congrArg Subtype.val he)
  · intro x
    rw [b.energy,b.ortho]
    exact first_order (h.nonneg _) (fun i => ⟨h.nonneg _,h.ordered i.isLt⟩) _

namespace Gauge
variable {t v : ℝ} {a b : UnitPhase} {c : Deck} {U : Region}

lemma comm (p : State) (A B : H →L[ℂ] H)
    (h : ∀ u, B (shift t u) = shift t (A u)) :
    transfer B (jet t p) = jet t (transfer A p) := by
  refine Prod.ext (h _) (PiLp.ext fun i => ?_)
  rw [transfer_apply,jet_snd,h,jet_snd,transfer_apply,transfer_fst,map_add,map_smul]

lemma clips (a b : ℝ) (t : ℝ) (p : State) :
    transfer (clip a b) (jet t p) = jet t (transfer (clip a b) p) := by
  apply comm
  intro u
  apply Lp.ext
  filter_upwards [clip_ae a b (shift t u),clip_ae a b u,act t u,act t (clip a b u)]
    with x h₀ h₁ h₂ h₃
  by_cases hx : x ∈ band a b <;> simp [h₀,h₁,h₂,h₃,hx]

lemma tiles (h : carrier t c.step * a.val = b.val) (p : State) :
    transfer (c.phaseTwist b).tile (jet t p) =
      jet t (transfer (c.phaseTwist a).tile p) := by
  apply comm
  intro u
  have hh : ∀ᵐ x ∂volume,
      shift t u (x-c.step) = carrier t (x-c.step)*u (x-c.step) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-c.step)).quasiMeasurePreserving.ae (act t u)
  apply Lp.ext
  filter_upwards [(c.phaseTwist b).tile_ae (shift t u), (c.phaseTwist a).tile_ae u,
    act t u,act t ((c.phaseTwist a).tile u),hh] with x h₀ h₁ h₂ h₃ h₄
  have he : carrier t x = carrier t (x-c.step)*carrier t c.step := by
    rw [← add,sub_add_cancel]
  rw [h₀,h₃,h₁,h₂]
  change carrier t x*u x + b.val * shift t u (x-c.step) =
    carrier t x*(u x+a.val*u (x-c.step))
  rw [h₄,he,← h]
  ring

lemma closed (h : carrier t c.step * a.val = b.val) {p : State}
    (hp : p ∈ (c.phaseTwist a).closed U) : jet t p ∈ (c.phaseTwist b).closed U := by
  refine closure_minimal (s := ((c.phaseTwist a).tests U : Set State))
    (t := jet t ⁻¹' ((c.phaseTwist b).closed U : Set State)) ?_
      (((c.phaseTwist b).tests U).isClosed_topologicalClosure.preimage (continuity t)) hp
  rintro x ⟨hx,y,hy,he⟩
  apply (c.phaseTwist b).includes
  refine ⟨?_,jet t y,test t hy,?_⟩
  · change transfer (clip 0 c.P) x = x at hx
    change transfer (clip 0 c.P) (jet t x) = _
    rw [clips,hx]
  · change transfer (c.phaseTwist a).tile x = transfer (clip 0 (c.P+c.P)) y at he
    change _ = transfer (clip 0 (c.P+c.P)) _
    rw [tiles h,he,clips]

def send (h : carrier t c.step * a.val = b.val) (U : Region) :
    (c.phaseTwist a).space U →ₗ[ℂ] (c.phaseTwist b).space U where
  toFun u := ⟨shift t u.val,dom_iff.mpr ⟨_,closed h ((c.phaseTwist a).grad_mem u)⟩⟩
  map_add' u v := Subtype.ext (map_add (shift t) u.val v.val)
  map_smul' z u := Subtype.ext (map_smul (shift t) z u.val)

lemma sent (h : carrier t c.step * a.val = b.val)
    (u : (c.phaseTwist a).space U) : ‖send h U u‖ = ‖u‖ := isometry t u.val

lemma gradient (h : carrier t c.step * a.val = b.val)
    (u : (c.phaseTwist a).space U) :
    ‖(c.phaseTwist b).grad U (send h U u)‖ ≤ ‖(c.phaseTwist a).grad U u‖ + |t| * ‖u‖ := by
  have he := (c.phaseTwist b).grad_eq (v:=send h U u) (closed h ((c.phaseTwist a).grad_mem u))
  rw [he]
  exact norm_K _ _

lemma perturb (ho : c.Opened U) (h : carrier t c.step * a.val = b.val) (j : ℕ) :
    √((c.phaseTwist b).eigen U j) ≤ √((c.phaseTwist a).eigen U j) + |t| := by
  obtain ⟨hp,R,hr,he⟩ :
      0 ≤ (c.phaseTwist a).eigen U j ∧
        ∃ R : Coeff j →ₗ[ℂ] (c.phaseTwist a).space U, Function.Injective R ∧
        ∀ x, ‖(c.phaseTwist a).grad U (R x)‖^2 ≤ (c.phaseTwist a).eigen U j * ‖R x‖^2 :=
    attained ((c.phaseTwist a).compact (c.phase_open ho a)) j
  let T := (send h U).comp R
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,((c.phaseTwist b).form U).minmax ⟨by positivity,T,?_,?_⟩⟩
  · intro x y hh
    apply hr
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← sent h,map_sub]
    change T x = T y at hh
    change ‖T x - T y‖ = 0
    rw [hh,sub_self,norm_zero]
  · intro x
    have hg : ‖(c.phaseTwist a).grad U (R x)‖ ≤ √((c.phaseTwist a).eigen U j)*‖R x‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hp]
      exact he x
    change ‖(c.phaseTwist b).grad U (send h U (R x))‖^2 ≤ _*‖send h U (R x)‖^2
    rw [sent,← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith only [gradient h (R x),hg]

lemma scaled (ho : c.Opened U) (hv : 0 < v) (h : carrier t c.step * a.val = b.val) (j : ℕ) :
    √((lane ho hv b).z j) ≤ √((lane ho hv a).z j) + √v*|t| := by
  rw [lane_z,lane_z,Real.sqrt_mul hv.le,Real.sqrt_mul hv.le,← mul_add]
  exact mul_le_mul_of_nonneg_left (perturb ho h _) (Real.sqrt_nonneg _)

end Gauge
end FlatContainers.Phase

