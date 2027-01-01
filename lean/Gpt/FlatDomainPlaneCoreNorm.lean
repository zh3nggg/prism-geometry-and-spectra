import Gpt.FlatDomainPlaneCoreTest
import Gpt.FlatDomainSobMult

/-!
Identifying the norms in the graph with physical real integrals.
-/
noncomputable section
namespace FlatContainers.PlaneCore
open MeasureTheory Set Filter Variational Sob
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set E} {d j : ℕ}

def density (e : Fin d → E) (f : E → ℝ) (x : E) := ∑ i, D (e i) f x ^ 2

variable [MeasurableSpace E] {μ : Measure E}

def kinetic (μ : Measure E) (e : Fin d → E) (f : E → ℝ) := ∫ x, density e f x ∂μ
def mass (μ : Measure E) (f : E → ℝ) := ∫ x, f x ^ 2 ∂μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma split_norm {f g : E → ℝ} {u v : Wave ℂ μ} (hu : u =ᵐ[μ] C f) (hv : v =ᵐ[μ] C g) :
    ‖u + Complex.I • v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  have he : ⟪u,v⟫_ℂ = ((∫ x, f x * g x ∂μ : ℝ):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hu,hv] with x hx hy
    rw [hx,hy,RCLike.inner_apply']
    simp [C]
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,he,norm_smul,Complex.norm_I,one_mul]
  simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma wave_eq {f : E → ℝ} {u : Wave ℂ μ} (hu : u =ᵐ[μ] C f) : ‖u‖^2 = mass μ f := by
  rw [wave_norm,mass]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  simp [hx,C]

variable [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : Fin d → E)

def frame (U : Set E) : RealPart (smooth μ e U) (core U) where
  view := lift μ e U
  inj := lift_inj μ e
  split := components μ e
  mass f g := split_norm (image_ae μ e f) (image_ae μ e g)
  cost f g := by
    rw [map_add,map_smul,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact split_norm (image_grad μ e f i) (image_grad μ e g i)

lemma frame_mass (f : core U) : ‖(frame μ e U).view f‖^2 = mass μ f.val :=
  wave_eq (image_ae μ e f)

lemma frame_cost (f : core U) :
    ‖(smooth μ e U).gradient ((frame μ e U).view f)‖^2 = kinetic μ e f.val := by
  have hi (i : Fin d) : Integrable (fun x => D (e i) f.val x ^ 2) μ :=
    ((continuous_D f.property.1 _).pow 2).integrable_of_hasCompactSupport
      ((support_D f.property.2.1 (e i)).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset (g:=fun t : ℝ => t^2) (by simp) _))
  rw [PiLp.norm_sq_eq_of_L2,kinetic]
  unfold density
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  exact wave_eq (image_grad μ e f i)

end FlatContainers.PlaneCore

