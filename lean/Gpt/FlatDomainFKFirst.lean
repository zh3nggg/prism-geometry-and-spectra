import Gpt.FlatDomainFKModulus
import Gpt.FlatDomainSobPhysical

/-!
From a scalar smooth inequality at area 3.14 to the normalized first
level bound on every finite-area open set. The final window theorem
retains only the geometric chart and transverse test inputs.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j n : ℕ} {a t : ℝ}

lemma test_bottom (hu : Body U) (hv : area U ≤ 3.14)
    {p : Pair ℂ (volume : Measure Point) 2}
    (hp : p ∈ test ℂ volume axes U) : 5.782*‖p.1‖^2 ≤ ‖p.2‖^2 := by
  obtain ⟨f,hf,hc,hs,h1,h2⟩ := hp
  have hm : ‖p.1‖^2 = ∫ z, ‖f z‖^2 := by
    rw [wave_norm]
    exact integral_congr_ae (h1.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  have hg (i : Fin 2) : ‖p.2 i‖^2 = ∫ z, ‖D (axes i) f z‖^2 := by
    rw [wave_norm]
    exact integral_congr_ae ((h2 i).mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  rw [hm,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,hg,hg]
  exact Disk.scalar hu hv hf hc hs

theorem form_bottom (hu : Body U) (hv : area U ≤ 3.14) (u : Domain U) :
    5.782*‖u.val‖^2 ≤ ‖G U u‖^2 := by
  let S : Set (Pair ℂ (volume : Measure Point) 2) := {p | 5.782*‖p.1‖^2 ≤ ‖p.2‖^2}
  have hc : IsClosed S := isClosed_le (continuous_const.mul (continuous_fst.norm.pow 2))
    (continuous_snd.norm.pow 2)
  have ht : (test ℂ volume axes U : Set (Pair ℂ (volume : Measure Point) 2)) ⊆ S :=
    fun _ hp => test_bottom hu hv hp
  have he : (u.val,G U u) ∈ closure (test ℂ volume axes U :
      Set (Pair ℂ (volume : Measure Point) 2)) := grad_mem u
  change (u.val,G U u) ∈ S
  exact closure_minimal ht hc he

theorem normalized_first (hu : Body U) (hv : area U ≤ 3.14) : 5.782 ≤ eigen U 1 := by
  apply le_csInf (show ((form U).admissible 1).Nonempty from
    finite_trials volume axes hu.opens hu.inhabited _)
  rintro a ⟨_,R,hr,he⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : Coeff 1)
  have hn : R x ≠ 0 := fun h => hx (hr (h.trans (map_zero R).symm))
  have hn' : 0 < ‖R x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  apply le_of_mul_le_mul_right _ hn'
  exact (form_bottom hu hv (R x)).trans (he x)

theorem first : First := by
  intro U hu
  let t := Real.sqrt (3.14 / area U)
  have ha := hu.pos
  have ht : 0 < t := by unfold t; positivity
  have hsq : t^2*area U = 3.14 := by
    unfold t
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ ha.ne']
  have hv : area (t • U) ≤ 3.14 := (area_scale ht _).trans hsq |>.le
  have hb := normalized_first (hu.scale ht) hv
  rw [← scale hu ht]
  calc
    (18.15 : ℝ) ≤ 3.14*5.782 := by norm_num
    _ ≤ 3.14*eigen (t • U) 1 := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by rw [← hsq]; ring

theorem geometric_window (c : Charts)
    (hu : Body U) (hj : 1 ≤ j) {E : ℝ} (he : area U * eigen U j ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  planar_window first c hu hj he

theorem geometric_all (c : Charts)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (eigen U)))
    (sine : (canonical compactness first).Sine H K) (hu : Body U) (hj : 1 ≤ j) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*j/8)) ∧
      ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i :=
  planar_all first c hc sine hu hj

theorem geometric_size (c : Charts)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (eigen U)))
    (sine : (canonical compactness first).Sine H K)
    (iso : (canonical compactness first).Isotropic)
    (hu : Body U) (hj : 1 ≤ j)
    (hm : ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ j → eigen V i < eigen U i) :
    Spectrum.Size U j (75*(j:ℝ)) :=
  planar_size first c hc sine iso hu hj hm

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.form_bottom
#print axioms FlatContainers.Plane.Dirichlet.normalized_first
#print axioms FlatContainers.Plane.Dirichlet.first
#print axioms FlatContainers.Plane.Dirichlet.geometric_window
#print axioms FlatContainers.Plane.Dirichlet.geometric_all
#print axioms FlatContainers.Plane.Dirichlet.geometric_size
