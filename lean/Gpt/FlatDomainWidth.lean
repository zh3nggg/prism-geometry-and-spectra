import Gpt.FlatDomainStrict
import Gpt.FlatDomainRotate

/-!
Diameter of any connected open part separated from its complement.
The cost of that part is proportional to its own Lebesgue area.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set Sections
open scoped ENNReal Pointwise

variable {U V X Y Z : Region} {n i : ℕ} {a : Bool} {P E b : ℝ} {S : Spectrum}
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma chord_scale {c : ℝ} (hc : 0 < c) (x y : Point) :
    chord (c • x) (c • y) = c*chord x y := by
  change Real.sqrt ((c*x.1-c*y.1)^2+(c*x.2-c*y.2)^2) = _
  rw [← mul_sub,← mul_sub,mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc.le]
  rfl

lemma side_eq (E : ℝ) : Real.sqrt (Slices.price E) = side (247/396) E := by
  unfold side Slices.price
  congr 1
  ring

namespace Spectrum

lemma width (data : S.Inputs H K) (iso : S.Isotropic) (hu : UnitArea U)
    (hconn : IsPreconnected U) (hn : 1 ≤ n) (hw : S.value U n ≤ E)
    (hblock : ∀ V, UnitArea V → S.Discount n U V → False)
    {x y : Point} (hx : x ∈ U) (hy : y ∈ U) :
    chord x y ≤ Real.sqrt (Slices.price E) := by
  have he := (S.positive hu.toBody hn).trans_le hw
  have hp : 0 < Slices.price E := by unfold Slices.price; positivity
  have hp' := Real.sqrt_pos.mpr hp
  by_contra! hwide
  obtain ⟨c,s,hs,hxy⟩ := align (hp'.trans hwide)
  have hc : IsPreconnected (rot c s '' U) :=
    hconn.image _ (rot c s).continuous_of_finiteDimensional.continuousOn
  have hgap : ¬ Gap (rot c s '' U) false (Real.sqrt (Slices.price E)) := by
    intro hg
    have hh := hg.length hp' hc (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    exact hwide.not_ge (hxy ▸ hh)
  have hw' := (iso c s hs hu n hn).le.trans hw
  obtain ⟨V,hv,b,hb,hb',hle⟩ := gain data (hu.rotate hs) hn hw' hp'
    (Real.sq_sqrt hp.le).symm.le hgap
  apply hblock V hv
  refine ⟨b,hb,hb',?_⟩
  intro i hi hin
  rw [← iso c s hs hu i hi]
  exact hle i hi hin

set_option maxHeartbeats 600000 in
lemma Minimal.chord_bound (h : S.Minimal n U) (data : S.Inputs H K) (iso : S.Isotropic)
    (hu : Body U) (hn : 1 ≤ n) (hx : Body X) (hy : Regular Y)
    (hd : Disjoint X Y) (he : U = X ∪ Y) (hconn : IsPreconnected X)
    {x y : Point} (h₁ : x ∈ X) (h₂ : y ∈ X) :
    chord x y ≤ area X*Real.sqrt (Slices.price (S.value U n)) := by
  let L := S.value U n
  let r := S.count X L
  let c := (Real.sqrt (area X))⁻¹
  have hr : 1 ≤ r := h.active data hu hn hx hy hd he
  have hw : S.value (normal X) r ≤ area X*L := by
    rw [S.value_normal hx hr]
    exact mul_le_mul_of_nonneg_left ((S.counts hx hr).mp le_rfl) hx.pos.le
  have hsm : Continuous (fun z : Point => c • z) := by fun_prop
  have hc : IsPreconnected (normal X) :=
    hconn.image (fun z => c • z) hsm.continuousOn
  have hh := width data iso (normal_unit hx) hc hr hw
    (fun _ hv hb => h.block data hu hn hx hy hd he hv hb)
    (show c • x ∈ normal X from ⟨x,h₁,rfl⟩)
    (show c • y ∈ normal X from ⟨y,h₂,rfl⟩)
  rw [chord_scale (scale_normal hx),← div_eq_inv_mul,div_le_iff₀ (Real.sqrt_pos.mpr hx.pos),
    mul_comm _ (Real.sqrt _),side_eq,side_scale hx.pos,← side_eq] at hh
  exact hh

theorem Minimal.part_diameter (h : S.Minimal n U) (data : S.Inputs H K) (iso : S.Isotropic)
    (hu : Body U) (hn : 1 ≤ n) (hx : Body X) (hy : Regular Y)
    (hd : Disjoint X Y) (he : U = X ∪ Y) (hconn : IsPreconnected X) :
    diameter X ≤ area X*Real.sqrt (Slices.price (S.value U n)) := by
  obtain ⟨x,hx'⟩ := hx.inhabited
  refine csSup_le ⟨_,x,hx',x,hx',rfl⟩ ?_
  rintro _ ⟨z,hz,w,hw,rfl⟩
  exact h.chord_bound data iso hu hn hx hy hd he hconn hz hw

end Spectrum
end FlatContainers.Plane
