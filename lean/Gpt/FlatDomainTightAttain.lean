import Gpt.FlatDomainSlimChoice

/-!
The endpoint for the planar square. An unimprovable list allows
translation of separated pieces. For a strict improvement, reserve
a common scale factor, pack slightly above the endpoint, then
restore area inside the target square by open enlargement.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Quota

open Real MeasureTheory Set Filter Sections Slices Dirichlet Envelope
open scoped ENNReal NNReal Topology Pointwise

variable {U X : Region} {P E F V : ℝ} {n j d : ℕ}

lemma reserve (hc : ∀ i, 1 ≤ i → i ≤ n → eigen X i < eigen U i) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, 1 ≤ i → i ≤ n → eigen X i < t^2*eigen U i := by
  have hh (i : Fin n) : ∀ᶠ t in 𝓝[<] (1:ℝ),
      eigen X (i.val+1) < t^2*eigen U (i.val+1) := by
    have h : Continuous (fun t : ℝ => t^2*eigen U (i.val+1)) := by fun_prop
    apply h.continuousWithinAt.eventually (lt_mem_nhds _)
    simpa using hc _ (Nat.succ_pos _) i.isLt
  have h₀ : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
  apply Eventually.exists (f := 𝓝[<] (1:ℝ))
  filter_upwards [h₀,self_mem_nhdsWithin,eventually_all.mpr hh] with t ht ht' he
  refine ⟨ht,ht',?_⟩
  rintro (_|i) hi hin
  · omega
  · exact he ⟨i,hin⟩

lemma spare (hE : 18 ≤ E) : 1 ≤ Footprint.allowance (Footprint.quota E) := by
  have hh : (1:ℝ) ≤ Footprint.quota E := by exact_mod_cast Footprint.ceiling hE
  have h₁ : 1 ≤ Family.Aperture.cost := by
    unfold Family.Aperture.cost
    exact le_add_of_nonneg_right (by positivity)
  have hc := Family.Aperture.cost_pos
  unfold Footprint.allowance Family.Aperture.improved
  linarith only [mul_le_mul_of_nonneg_left hh hc.le,h₁]

theorem endpoint (hu : Body U) (hn : 1 ≤ n) (he : area U*eigen U n ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧
      Y ⊆ square (Real.sqrt (area U*Footprint.allowance (Footprint.quota E))) ∧
      ((∀ i, 1 ≤ i → eigen Y i = eigen U i) ∨
       (∀ i, 1 ≤ i → i ≤ n → eigen Y i < eigen U i)) := by
  by_cases hm : Endpoint.Minimal U n
  · obtain ⟨Y,hy,ha,hs,hc⟩ := Slim.repack hu hn hm he
    exact ⟨Y,hy,ha,hs,Or.inl hc⟩
  unfold Endpoint.Minimal at hm
  push Not at hm
  obtain ⟨X,hx,ha,hc⟩ := hm
  have hw : area X*eigen X n ≤ E := by
    rw [ha]
    exact (mul_le_mul_of_nonneg_left (hc n hn le_rfl).le hu.pos.le).trans he
  obtain ⟨t,ht,ht',hr⟩ := reserve hc
  let L := Footprint.allowance (Footprint.quota E)
  have hl : 1 ≤ L := spare (Slim.energy hu hn he)
  have h₀ := zero_lt_one.trans_le hl
  have hlt : Real.sqrt L < Real.sqrt L/t :=
    (lt_div_iff₀ ht).mpr (mul_lt_of_lt_one_right (Real.sqrt_pos.mpr h₀) ht')
  obtain ⟨W,hw',ha',hs,hb⟩ := Slim.scaled hx hn hw hlt
  rw [ha] at hs ha'
  have hs' : t • W ⊆ square (Real.sqrt (area U*L)) := by
    have h := scale_square hs ht
    rwa [mul_left_comm t, mul_div_cancel₀ _ ht.ne',← Real.sqrt_mul hu.pos.le] at h
  have harea : area (t • W) ≤ area U := by
    rw [area_scale ht,ha']
    exact mul_le_of_le_one_left hu.pos.le (pow_le_one₀ ht.le ht'.le)
  have hf : area U ≤ Real.sqrt (area U*L)^2 := by
    rw [Real.sq_sqrt (mul_nonneg hu.pos.le h₀.le)]
    exact le_mul_of_one_le_right hu.pos.le hl
  obtain ⟨Y,hy,hi,hy',ha''⟩ :=
    Aperture.fill (hw'.scale ht) hs' (Real.sqrt_nonneg _) harea hf
  refine ⟨Y,hy,ha'',hy',Or.inr fun i hi' hin => ?_⟩
  refine (Dirichlet.antitone (hw'.scale ht) hi i).trans_lt ?_
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  rw [Dirichlet.scale hw' ht]
  exact (hb i hi' hin).trans_lt (hr i hi' hin)

end FlatContainers.Plane.Roll.Quota
#print axioms FlatContainers.Plane.Roll.Quota.reserve
#print axioms FlatContainers.Plane.Roll.Quota.endpoint
