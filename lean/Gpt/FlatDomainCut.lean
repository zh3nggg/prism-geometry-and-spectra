import Gpt.FlatDomainModes
import Gpt.FlatDomainForm

/-!
The cut maps encode multiplication by χ and χ². We use only their
moment identities, the range condition on χ and the IMS identity.
The norm loss, the centered spectral term and the derivative bound
are derived for every unit vector.
-/
noncomputable section
namespace FlatContainers.Variational
open Real MeasureTheory Sections Sections.Family
open scoped NNReal InnerProductSpace

variable {N j : ℕ} {a : Fin j → ℝ} {μ E m z : ℝ}
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {f : Family} {p : Partition f.B N}

structure Cut (d : Modes f p a H K) (T : Form H K) (z : ℝ) where
  R : Coeff j →ₗ[ℂ] T.domain
  Z : Coeff j →ₗ[ℂ] H
  overlap : ∀ x, (⟪d.basis x,Z x⟫_ℂ).re = ‖R x‖^2
  second : ∀ x, moment (f.push p (d.n x)) z 2 = ‖R x‖^2
  fourth : ∀ x, moment (f.push p (d.n x)) z 4 = ‖Z x‖^2
  ims : ∀ x, ‖T.gradient (R x)‖^2 = (⟪d.basis (diag a x),Z x⟫_ℂ).re +
    derivative (f.push p (f.cost (d.n x))) z

namespace Cut
variable {d : Modes f p a H K} {T : Form H K} (c : Cut d T z)
    {x : Coeff j}

lemma mass_loss (hz : 0 < z) (hx : ‖x‖ = 1) :
    1-2*d.M/z ≤ ‖c.R x‖^2 ∧
    1-2*‖c.R x‖^2 + ‖c.Z x‖^2 ≤ 32*d.M/(27*z) := by
  let h := d.original x
  let _ := push_finite p h.integrable
  have hi := push_integrable p h.measurable h.positive (d.weighted x).integrable
  have hh : (f.push p (d.n x)).real Set.univ = 1 := by
    rw [push_total p h.measurable h.positive,d.mass,hx,one_pow]
  have hm : first (f.push p (d.n x)) ≤ d.M := by
    rw [push_first p h.measurable h.positive,d.eta_mass]
    simpa only [hx,one_pow,mul_one] using d.mass_bound x
  have hc := cutoff_moments hz hi hh hm
  rwa [c.second,c.fourth] at hc

lemma shifted (hz : 0 < z) (hx : ‖x‖ = 1) (hm : d.M ≤ 1.63)
    (hμ : 0 < μ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) :
    (⟪d.basis (diag a x),c.Z x⟫_ℂ).re/μ ≤ ‖c.R x‖^2 + 0.49/z := by
  have hh := centered_inner hμ.le ha d.basis x (c.Z x) hx
  rw [c.overlap] at hh
  refine Flat.centered hz ?_ (c.mass_loss hz hx).2 hm
  apply (div_le_iff₀ hμ).mpr
  linarith only [hh]

lemma derivative_estimate (hz : 0 < z) (hx : ‖x‖ = 1) (hμ : 18 ≤ μ)
    (hder : 4*(0.228*d.Y+0.016*μ*d.M) ≤ 2.35*μ) :
    derivative (f.push p (f.cost (d.n x))) z ≤ 2.35*(1+1/z)/z*μ := by
  have hi := push_cost_integrable p (d.original x) (d.weighted x)
  refine (derivative_bound hz hi).trans ?_
  rw [push_cost_first p (d.original x)]
  have he := d.eta_cost hμ x
  rw [hx,one_pow,mul_one] at he
  have hs := mul_le_mul_of_nonneg_left
    (show 4*(∫ s, f.cost (damp p (d.n x)) s ∂f.base) ≤ 2.35*μ by linarith only [he,hder])
    (show 0 ≤ (1+1/z)/z by positivity)
  exact hs.trans (le_of_eq (by ring))

lemma unit (hE : 18 ≤ E) {p : Partition f.B (Slices.arcs E)}
    {d : Modes f p a H K} (c : Cut d T z)
    (hp : f.EqualMass p) (hμ : 18 ≤ μ) (hμ' : μ ≤ E)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ μ) (hz : 0 < z) (hm : m < 1)
    (hpay : 10/3 ≤ m*z) (hx : ‖x‖ = 1) :
    0 < ‖c.R x‖^2 ∧
      (1-m)*‖T.gradient (c.R x)‖^2 ≤ (1-m/100)*μ*‖c.R x‖^2 := by
  have hu : 0 < μ := by linarith only [hμ]
  obtain ⟨_,hma,hder⟩ := d.bounds hE hp hμ hμ' ha
  have hc := c.shifted hz hx hma hu ha
  have hd := derivative_estimate hz hx hμ hder
  have hq : ‖T.gradient (c.R x)‖^2/μ ≤ ‖c.R x‖^2 + (2.84+2.35/z)/z := by
    refine Flat.rayleigh hz hc ?_
    rw [c.ims,add_div]
    exact add_le_add le_rfl ((div_le_iff₀ hu).mpr hd)
  have hn : 1-3.26/z ≤ ‖c.R x‖^2 := by
    linarith only [(c.mass_loss hz hx).1,div_le_div_of_nonneg_right
      (show 2*d.M ≤ 3.26 by linarith only [hma]) hz.le]
  obtain ⟨hpos,hcost⟩ := Flat.cutoff hz hm hpay hn hq
  have hh := (div_le_iff₀ hpos).mp hcost
  rw [← mul_div_assoc] at hh
  exact ⟨hpos, ((div_le_iff₀ hu).mp hh).trans (le_of_eq (by ring))⟩

end Cut
end FlatContainers.Variational
