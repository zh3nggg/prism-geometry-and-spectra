import Gpt.FlatDomainTightQuota

/-!
A tangent estimate at 7/8 retains more mass after a cut. Together
with the same IMS and fourth-moment estimates as before, the resulting
gain is at least one ninth of the fraction removed, simultaneously on
the entire prefix.
-/
noncomputable section
namespace FlatContainers.Variational
open Real MeasureTheory Sections Sections.Family
open scoped NNReal InnerProductSpace

variable {ρ : Measure ℝ≥0} {z N₀ m q : ℝ}

lemma tangent (z : ℝ) (y : ℝ≥0) :
    63/64-(1.75/z)*(y:ℝ) ≤ χ z y ^ 2 := by
  have hm : 1 - (y:ℝ)/z ≤ χ z y := le_max_left _ _
  rw [show (1.75/z)*(y:ℝ) = 1.75*((y:ℝ)/z) by ring]
  linarith only [hm,sq_nonneg (χ z y-7/8)]

lemma retained [IsFiniteMeasure ρ] (hz : 0 < z)
    (hi : Integrable (fun y : ℝ≥0 => (y:ℝ)) ρ)
    (hρ : ρ.real Set.univ = 1) (hm : first ρ ≤ 1.63) :
    63/64-2.8525/z ≤ moment ρ z 2 := by
  have h₂ := integrable_chi (ρ := ρ) hz 2
  have h₁ := integrable_const (μ := ρ) (63/64:ℝ)
  have hh := integral_mono (h₁.sub (hi.const_mul (1.75/z))) h₂ (tangent z)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub h₁ (hi.const_mul (1.75/z)), integral_const_mul,
    integral_const,hρ,one_smul] at hh
  refine le_trans ?_ hh
  rw [show 2.8525/z = 1.75/z*1.63 by ring]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hm (by positivity)) _

lemma ninth (hz : 0 < z) (hm : m < 1) (hpay : 10/3 ≤ m*z)
    (hn : 63/64-2.8525/z ≤ N₀) (hq : q ≤ N₀+(2.84+2.35/z)/z) :
    0 < N₀ ∧ (1-m)*q/N₀ ≤ 1-m/9 := by
  have hm0 : 0 < m := pos_of_mul_pos_left (by linarith only [hpay] : 0 < m*z) hz.le
  have h₀ : 10/3 < z := by linarith only [hpay,mul_lt_mul_of_pos_right hm hz]
  have hn0 : 0 < N₀ := by
    linarith only [hn,(div_lt_iff₀ hz).mpr (show 2.8525 < 63/64*z by linarith only [h₀])]
  have h₁ : 2.35/z ≤ 0.705*m := (div_le_iff₀ hz).mpr (by linarith only [hpay])
  have h₂ : (1-m)*(2.84+0.705*m)+8/9*2.8525*m < 8/9*(63/64)*(10/3) := by
    linarith only [hm0,sq_nonneg (m-0.29)]
  have h₃ : (1-m)*((2.84+2.35/z)/z) ≤ 8/9*m*(63/64-2.8525/z) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hz).mpr
    rw [mul_assoc,sub_mul (63/64) (2.8525/z) z,div_mul_cancel₀ _ hz.ne']
    linarith only [h₂,hpay,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hm.le)]
  refine ⟨hn0,(div_le_iff₀ hn0).mpr ?_⟩
  linarith only [h₃,mul_le_mul_of_nonneg_left hn (show 0 ≤ 8/9*m by positivity),
    mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hm.le)]

variable {N j : ℕ} {a : Fin j → ℝ} {μ E : ℝ}
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {f : Family} {p : Partition f.B N}


namespace Cut
variable {d : Modes f p a H K} {T : Form H K} (c : Cut d T z)
    {x : Coeff j}

lemma mass_keep (hz : 0 < z) (hx : ‖x‖ = 1) (hM : d.M ≤ 1.63) :
    63/64-2.8525/z ≤ ‖c.R x‖^2 := by
  let h := d.original x
  let _ := push_finite p h.integrable
  have hi := push_integrable p h.measurable h.positive (d.weighted x).integrable
  have hh : (f.push p (d.n x)).real Set.univ = 1 := by
    rw [push_total p h.measurable h.positive,d.mass,hx,one_pow]
  have hm : first (f.push p (d.n x)) ≤ d.M := by
    rw [push_first p h.measurable h.positive,d.eta_mass]
    simpa only [hx,one_pow,mul_one] using d.mass_bound x
  have hc := retained hz hi hh (hm.trans hM)
  rwa [c.second] at hc

lemma unit_ninth (hE : 18 ≤ E) {p : Partition f.B (Slices.arcs E)}
    {d : Modes f p a H K} (c : Cut d T z)
    (hp : f.EqualMass p) (hμ : 18 ≤ μ) (hμ' : μ ≤ E)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) (hz : 0 < z) (hm : m < 1)
    (hpay : 10/3 ≤ m*z) (hx : ‖x‖ = 1) :
    0 < ‖c.R x‖^2 ∧
      (1-m)*‖T.gradient (c.R x)‖^2 ≤ (1-m/9)*μ*‖c.R x‖^2 := by
  have hu : 0 < μ := by linarith only [hμ]
  obtain ⟨_,hma,hder⟩ := d.bounds hE hp hμ hμ' ha
  have hc := c.shifted hz hx hma hu ha
  have hd := derivative_estimate hz hx hμ hder
  have hq : ‖T.gradient (c.R x)‖^2/μ ≤ ‖c.R x‖^2 + (2.84+2.35/z)/z := by
    refine Flat.rayleigh hz hc ?_
    rw [c.ims,add_div]
    exact add_le_add le_rfl ((div_le_iff₀ hu).mpr hd)
  obtain ⟨hpos,hcost⟩ := ninth hz hm hpay (c.mass_keep hz hx hma) hq
  have hh := (div_le_iff₀ hpos).mp hcost
  rw [← mul_div_assoc] at hh
  exact ⟨hpos, ((div_le_iff₀ hu).mp hh).trans (le_of_eq (by ring))⟩

end Cut

theorem Cut.compare_ninth {p : Partition f.B (Slices.arcs E)} (hE : 18 ≤ E)
    {T : Form H K} {d : Modes f p a H K} (c : Cut d T z)
    (hp : f.EqualMass p) (hμ : 18 ≤ μ) (hμ' : μ ≤ E)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) (hz : 0 < z) (hm : m < 1)
    (hpay : 10/3 ≤ m*z) :
    Function.Injective c.R ∧
    (∀ x, (1-m)*‖T.gradient (c.R x)‖^2 ≤ (1-m/9)*μ*‖c.R x‖^2) ∧
    (1-m)*T.level j ≤ (1-m/9)*μ := by
  let b := (1-m/9)*μ/(1-m)
  have h₀ : 0 < 1-m := sub_pos.mpr hm
  have hb : 0 ≤ b :=
    div_nonneg (mul_nonneg (by linarith only [hm]) (by linarith only [hμ])) h₀.le
  have he (x : Coeff j) :
      ‖T.gradient (c.R x)‖^2 ≤ b * ‖c.R x‖^2 ↔
      (1-m)*‖T.gradient (c.R x)‖^2 ≤ (1-m/9)*μ*‖c.R x‖^2 := by
    unfold b
    rw [div_mul_eq_mul_div,le_div_iff₀ h₀,mul_comm _ (1-m)]
  have hs (x : Coeff j) (hx : ‖x‖ = 1) :
      0 < ‖c.R x‖^2 ∧ ‖T.gradient (c.R x)‖^2 ≤ b * ‖c.R x‖^2 := by
    rw [he]
    exact c.unit_ninth hE hp hμ hμ' ha hz hm hpay hx
  obtain ⟨hj,hc,_,hu⟩ := T.sphere c.R hb hs
  refine ⟨hj,fun x => (he x).mp (hc x),?_⟩
  rw [mul_comm (1-m)]
  exact (le_div_iff₀ h₀).mp hu

end FlatContainers.Variational
#print axioms FlatContainers.Variational.ninth
#print axioms FlatContainers.Variational.Cut.compare_ninth

namespace FlatContainers.Plane.Roll
open FlatContainers.Plane.Cylinder Sections Sections.Family Metric
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

namespace Deck
open Slices

variable (c : Deck) {U : Region} {j : ℕ} {E t b : ℝ}

lemma gain_ninth (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (d : c.WidthOf U) (p : Partition d.B (arcs (max E 18)))
    (hp' : (d.family hu).EqualMass p) (ht : (d.family hu).GoodCut p t)
    (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (cutter d p ht.positive).w (b,y) = 0)
    (hj : 1 ≤ j) (he : c.eigen U j ≤ E) :
    area (c.slit (kept d p t) b) * Dirichlet.eigen (c.slit (kept d p t) b) j ≤
      (1-(1-area (c.slit (kept d p t) b))/9)*c.eigen U j := by
  let V := c.slit (kept d p t) b
  have hv : Body V := c.valid (kept_body d p ho hu ht) hb
  have hv' : area V = 1 - mass (d.family hu).occupied p.δ t := kept_area d p ho hu t hb
  let m := mass (d.family hu).occupied p.δ t
  have hm : 0 < m := ht.removed
  obtain ⟨B,_⟩ := c.initial ho j
  let R := cut d ho hu p B ht.positive hb hz (included d p ht.positive b)
  have hμ : max (c.eigen U j) 18 ≤ max E 18 :=
    max_le_max he le_rfl
  have hcol (i : Fin j) :
      0 ≤ prefixV (c.eigen U) j i ∧ prefixV (c.eigen U) j i ≤ max (c.eigen U j) 18 :=
    ⟨(c.compact ho).nonneg _,((c.compact ho).ordered i.isLt).trans (le_max_left _ _)⟩
  have h := (R.compare_ninth (le_max_right E 18) hp' (le_max_right (c.eigen U j) 18)
    hμ hcol (levelZ_pos ht.positive) ht.survives ht.cost).2.2
  change (1-m)*Dirichlet.eigen V j ≤ (1-m/9)*max (c.eigen U j) 18 at h
  have hmin : 18 ≤ c.eigen U j := by
    by_contra! hh
    rw [max_eq_right hh.le] at h
    have hf := (Dirichlet.first V hv).trans (mul_le_mul_of_nonneg_left
      (Dirichlet.ordered hv hj) hv.pos.le)
    rw [hv'] at hf
    change 18.15 ≤ (1-m)*Dirichlet.eigen V j at hf
    linarith only [hf,h,hm]
  change area V * Dirichlet.eigen V j ≤ (1-(1-area V)/9)*c.eigen U j
  rw [hv',sub_sub_cancel]
  rwa [max_eq_left hmin] at h

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.gain_ninth

