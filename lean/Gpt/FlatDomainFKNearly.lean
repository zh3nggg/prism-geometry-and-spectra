import Gpt.FlatDomainFKGain

/-!
Almost-minimizers of the first radial moment have uniformly small height
outside the disk. Existence of an actual minimizing rearrangement is
unnecessary for the spectral inequality.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric EuclideanGeometry
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {a b x y : ℂ} {f g : ℂ → ℝ} {L : ℝ≥0}

variable {R δ : ℝ}

def orbit (L : ℝ≥0) (R : ℝ) (f : ℂ → ℝ) :=
  {z : ℝ | ∃ g, Profile L R g ∧ area g = area f ∧ mass g = mass f ∧
    energy g = energy f ∧ moment g = z}

theorem nearly (h : Profile L R f) (hv : area f ≤ 3.14) (hδ : 0 < δ) :
    ∃ g, Profile L R g ∧ area g = area f ∧ mass g = mass f ∧ energy g = energy f ∧
      ∀ b : ℂ, 1 ≤ ‖b‖ → g b ≤ δ := by
  have hn : (orbit L R f).Nonempty := ⟨_,f,h,rfl,rfl,rfl,rfl⟩
  have hb : BddBelow (orbit L R f) := by
    refine ⟨0,?_⟩
    rintro z ⟨g,hg,_,_,_,rfl⟩
    exact integral_nonneg (fun x => mul_nonneg (norm_nonneg _) (hg.sign _))
  let m := sInf (orbit L R f)
  have he : m < m + budget L δ/2 := lt_add_of_pos_right _ (half_pos (budget_pos L hδ))
  obtain ⟨z,⟨g,hg,ha,hm,hq,rfl⟩,hz⟩ := exists_lt_of_csInf_lt hn he
  refine ⟨g,hg,ha,hm,hq,?_⟩
  intro b h1
  by_contra! hgt
  obtain ⟨a,har,h0⟩ := inside_zero hg (ha.le.trans hv)
  have hab : ‖a‖ < ‖b‖ := by linarith
  have hp : moment (polar a b g) ∈ orbit L R f :=
    ⟨_,hg.moved hab.le,(hg.polar_area hab.le).trans ha,(hg.polar_mass hab.le).trans hm,
      (hg.polar_energy hab).trans hq,rfl⟩
  have hl : m ≤ moment (polar a b g) := csInf_le hb hp
  linarith [decrease hg har h1 hδ h0 hgt]

def cap (δ : ℝ) (f : ℂ → ℝ) (x : ℂ) := max (f x - δ) 0

lemma cap_profile (h : Profile L R f) (hδ : 0 ≤ δ) : Profile L R (cap δ f) := by
  have hl : LipschitzWith L (fun x => f x - δ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_right]
    exact h.lip.dist_le_mul x y
  refine ⟨hl.max_const 0,fun _ => le_max_right _ _,?_⟩
  intro x hx
  rw [cap,h.vanish x hx,max_eq_right (sub_nonpos.mpr hδ)]

lemma cap_gradient (h : Profile L R f) (δ : ℝ) (x : ℂ) :
    density (cap δ f) x ≤ density f x := by
  by_cases hx : δ < f x
  · have hh : cap δ f =ᶠ[𝓝 x] fun y => f y - δ := by
      filter_upwards [h.lip.continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact max_eq_left (sub_nonneg.mpr hy.le)
    rw [density,density,hh.fderiv_eq,fderiv_sub_const]
  · have hh : IsLocalMin (cap δ f) x := by
      have he : cap δ f x = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))
      exact Eventually.of_forall fun _ => he.le.trans (le_max_right _ _)
    rw [density,hh.fderiv_eq_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _

lemma cap_energy (h : Profile L R f) (hδ : 0 ≤ δ) : energy (cap δ f) ≤ energy f :=
  integral_mono (cap_profile h hδ).gradient_i h.gradient_i (cap_gradient h δ)

lemma cap_point (h : Profile L R f) (hδ : 0 ≤ δ) (x : ℂ) :
    f x^2 ≤ cap δ f x^2 + 2*δ*((region f).indicator (fun _ => (1:ℝ)) x + f x^2) := by
  by_cases hx : x ∈ region f
  · rw [indicator_of_mem hx]
    have hb : f x ≤ 1 + f x^2 := by nlinarith [sq_nonneg (f x - 1)]
    have hp := mul_le_mul_of_nonneg_left hb hδ
    unfold cap
    rcases le_total δ (f x) with h1|h1
    · rw [max_eq_left (sub_nonneg.mpr h1)]
      nlinarith [sq_nonneg δ]
    · rw [max_eq_right (sub_nonpos.mpr h1)]
      nlinarith [mul_le_mul_of_nonneg_right h1 (h.sign x)]
  · have hz : f x = 0 := le_antisymm (le_of_not_gt hx) (h.sign _)
    rw [indicator_of_notMem hx,hz]
    nlinarith [sq_nonneg (cap δ f x)]

lemma cap_mass (h : Profile L R f) (hδ : 0 ≤ δ) :
    mass f ≤ mass (cap δ f) + 2*δ*(area f + mass f) := by
  have hi := (cap_profile h hδ).mass_i
  have hj : Integrable (fun x => (region f).indicator (fun _ => (1:ℝ)) x + f x^2) :=
    h.occupied_i.add h.mass_i
  have hh := integral_mono h.mass_i (hi.add (hj.const_mul (2*δ))) (cap_point h hδ)
  simp only [Pi.add_apply] at hh
  rw [integral_add hi (hj.const_mul (2*δ)),integral_const_mul,
    integral_add h.occupied_i h.mass_i] at hh
  unfold mass area
  rw [← integral_indicator_one h.region_open.measurableSet]
  exact hh

end FlatContainers.Disk
#print axioms FlatContainers.Disk.nearly
#print axioms FlatContainers.Disk.cap_mass
#print axioms FlatContainers.Disk.cap_energy
