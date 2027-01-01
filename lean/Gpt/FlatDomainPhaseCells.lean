import Gpt.FlatDomainPhaseMeter

/-!
Unitary horizontal translations, clipping identities and the measure of
a finite cover opened in the plane.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open Prism.ShapeGap.Transport
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def tau (x : ℝ) : H →L[ℂ] H :=
  (move ℂ volume (x,0) zero_lt_one).mkContinuous 1 fun u => by
    rw [one_mul]
    exact le_of_sq_le_sq (by simp [move_norm]) (norm_nonneg _)

lemma tau_norm (x : ℝ) (u : H) : ‖tau x u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖move ℂ volume (x,0) zero_lt_one u‖^2 = _
  simp [move_norm]

lemma tau_ae (x : ℝ) (u : H) :
    ⇑(tau x u) =ᵐ[volume] fun z => u (z-(x,0)) := by
  change ⇑(move ℂ volume (x,0) zero_lt_one u) =ᵐ[volume] _
  simpa only [back,inv_one,one_smul,Function.comp_def,sub_eq_add_neg] using
    move_ae (x,0) zero_lt_one u

lemma tau_add (x y : ℝ) (u : H) : tau x (tau y u) = tau (x+y) u := by
  have hh : ∀ᵐ z ∂volume,
      tau y u (z-(x,0)) = u (z-(x,0)-(y,0)) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-(x,0):Point)).quasiMeasurePreserving.ae (tau_ae y u)
  apply Lp.ext
  filter_upwards [tau_ae x (tau y u),tau_ae (x+y) u,hh] with z h₀ h₁ h₂
  rw [h₀,h₁,h₂,sub_sub]
  simp

lemma tau_zero (u : H) : tau 0 u = u := by
  apply Lp.ext
  filter_upwards [tau_ae 0 u] with z hz
  simpa only [show ((0,0):Point) = 0 from rfl,sub_zero] using hz

lemma tau_inner (x : ℝ) (u v : H) : ⟪tau (-x) u,v⟫_ℂ = ⟪u,tau x v⟫_ℂ := by
  let A : H →ₗᵢ[ℂ] H := ⟨(tau x).toLinearMap,tau_norm x⟩
  have hh := A.inner_map_map (tau (-x) u) v
  change ⟪tau x (tau (-x) u),tau x v⟫_ℂ = _ at hh
  rw [tau_add,add_neg_cancel,tau_zero] at hh
  exact hh.symm

lemma moved_clip (x a b : ℝ) (u : H) : tau x (clip a b u) = clip (x+a) (x+b) (tau x u) := by
  have hh : ∀ᵐ z ∂volume, clip a b u (z-(x,0)) = (band a b).indicator (⇑u) (z-(x,0)) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-(x,0):Point)).quasiMeasurePreserving.ae (clip_ae a b u)
  apply Lp.ext
  filter_upwards [tau_ae x (clip a b u),clip_ae (x+a) (x+b) (tau x u),tau_ae x u,hh]
    with z h₀ h₁ h₂ h₃
  have he : z-(x,0) ∈ band a b ↔ z ∈ band (x+a) (x+b) := by
    change a < z.1-x ∧ z.1-x ≤ b ↔ x+a < z.1 ∧ z.1 ≤ x+b
    constructor <;> intro h <;> constructor <;> linarith
  by_cases hy : z ∈ band (x+a) (x+b)
  · rw [h₀,h₁,h₃,indicator_of_mem (he.mpr hy),indicator_of_mem hy,h₂]
  rw [h₀,h₁,h₃,indicator_of_notMem (mt he.mp hy),indicator_of_notMem hy]

lemma translate_pair (x : ℝ) {p : State} {U V : Region}
    (hp : p ∈ Sob.test ℂ volume axes U) (hV : ∀ z ∈ U, z+(x,0) ∈ V) :
    transfer (tau x) p ∈ Sob.test ℂ volume axes V := by
  have hh := both_test (x,0) zero_lt_one hp
  have hv : ((x,0):Point) +ᵥ ((1:ℝ) • U) ⊆ V := by
    rw [one_smul]
    rintro _ ⟨z,hz,rfl⟩
    change (x,0)+z ∈ V
    rw [add_comm]
    exact hV z hz
  have he : transfer (tau x) p = both (x,0) zero_lt_one p := by
    refine Prod.ext rfl (PiLp.ext fun i => ?_)
    change tau x (p.2 i) = (1:ℝ)⁻¹ • move ℂ volume (x,0) zero_lt_one (p.2 i)
    rw [inv_one,one_smul]
    rfl
  rw [he]
  exact Sob.test_mono hv hh

variable (c : Deck) {U : Region}

def cut (q : ℕ) (U : Region) := U ∩ strip 0 (q*c.P)

lemma cell_shift (n : ℕ) : (n:ℝ)*c.P + c.P = (n+1:ℕ)*c.P := by push_cast; ring

lemma periodic (hp : c.Periodic U) (n : ℕ) (x : Point) :
    x+(n*c.P,0) ∈ U ↔ x ∈ U := by
  induction n with
  | zero => simp [show ((0,0):Point) = 0 from rfl]
  | succ n ih =>
    rw [← cell_shift]
    have he : (n*c.P+c.P,0) = (n*c.P,0)+c.step := by simp [Deck.step]
    rw [he,← add_assoc,hp,ih]

lemma back_periodic (hp : c.Periodic U) (n : ℕ) (x : Point) :
    x+(-(n*c.P),0) ∈ U ↔ x ∈ U := by
  rw [← periodic c hp n (x+(-(n*c.P),0)),add_assoc]
  simp [show ((0,0):Point) = 0 from rfl]

lemma volume_piece (ho : c.Opened U) (n : ℕ) :
    volume (U ∩ band (n*c.P) ((n+1:ℕ)*c.P)) = volume (U ∩ band 0 c.P) := by
  have hh := (measurePreserving_add_right volume ((n*c.P,0):Point)).measure_preimage
    (ho.opens.measurableSet.inter (band_meas (n*c.P) ((n+1:ℕ)*c.P))).nullMeasurableSet
  have he : (fun x : Point => x+(n*c.P,0)) ⁻¹' (U ∩ band (n*c.P) ((n+1:ℕ)*c.P)) =
      U ∩ band 0 c.P := by
    ext x
    simp only [mem_preimage,mem_inter_iff,periodic c ho.per n,Roll.band,mem_Ioc,Prod.fst_add]
    rw [← cell_shift]
    exact and_congr_right (fun _ => by constructor <;> intro h <;> constructor <;> linarith)
  rw [he] at hh
  exact hh.symm

lemma cut_size (ho : c.Opened U) (q : ℕ) :
    volume (cut c q U) = q*volume (c.slit U 0) := by
  have hh : volume (cut c q U) = volume (U ∩ band 0 (q*c.P)) := by
    apply measure_congr
    filter_upwards [band_ae 0 (q*c.P)] with z hz
    exact and_congr_right fun _ => hz.symm
  rw [hh,c.slit_ae]
  clear hh
  induction q with
  | zero => simp [Roll.band]
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ)*c.P := mul_nonneg (Nat.cast_nonneg _) c.pos.le
    have hh : (n:ℝ)*c.P ≤ (n+1:ℕ)*c.P := by rw [← cell_shift]; linarith [c.pos]
    rw [band_add hn hh,inter_union_distrib_left,measure_union
      ((band_disjoint _ _ _).mono inter_subset_right inter_subset_right)
      (ho.opens.measurableSet.inter (band_meas _ _)),ih,volume_piece c ho n]
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,zero_add]

lemma cut_area (ho : c.Opened U) (q : ℕ) :
    area (cut c q U) = q*area (c.slit U 0) := by
  simp only [area,Measure.real,cut_size c ho,ENNReal.toReal_mul,ENNReal.toReal_natCast]

lemma cut_body (ho : c.Opened U) {q : ℕ} (hq : 0 < q) : Body (cut c q U) := by
  refine ⟨⟨ho.opens.inter (strip_open _ _),?_⟩,?_⟩
  · rw [cut_size c ho]
    exact ENNReal.mul_ne_top (by simp) ho.base.finite
  obtain ⟨z,hz,hz'⟩ := ho.base.inhabited
  have hh := hz'.2
  rw [zero_add] at hh
  exact ⟨z,hz,hz'.1,hh.trans_le (le_mul_of_one_le_left c.pos.le
    (by exact_mod_cast hq : (1:ℝ) ≤ q))⟩

lemma cut_inside (hp : c.Periodic U) {q : ℕ} (hq : 0 < q) {p : State}
    (h : p ∈ Sob.graph ℂ volume axes (cut c q U)) :
    transfer (clip 0 (q*c.P)) p = p := by
  let C : Deck := ⟨q*c.P,mul_pos (Nat.cast_pos.mpr hq) c.pos,1,norm_one⟩
  have hC : C.Periodic U := periodic c hp q
  have he : C.slit U 0 = cut c q U := by rw [Deck.slit,zero_add]; rfl
  rw [← he] at h
  exact transfer_clip.mpr (C.inside (C.slit_inclusion hC h))

end FlatContainers.Phase.Cells

