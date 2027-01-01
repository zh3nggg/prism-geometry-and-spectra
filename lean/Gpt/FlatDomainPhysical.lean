import Gpt.FlatDomainSquare
import Gpt.FlatDomainCore

/-!
Comparison in physical scale, for any positive input area. The unrestricted
theorem uses the compact core and two matrix moment identities on bounded
domains, without an a priori spectral window or a ratio estimate as input.
-/
noncomputable section
namespace FlatContainers.Plane.Spectrum
open Real MeasureTheory Set Variational Envelope
open scoped ENNReal Pointwise

variable {U V X : Region} {j n k d : ℕ} {E : ℝ} {S : Spectrum}
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem cap (core : S.Core H K) (sine : S.Sine H K) (hu : UnitArea U) (hn : 1 ≤ n) :
    ∃ V, UnitArea V ∧ S.LE n V U ∧ S.value V n < 75*(n:ℝ) := by
  by_cases h : S.LE n (square 1) U
  · exact ⟨_,unit_square,h,by linarith only [sine.reference hn,Nat.cast_nonneg (α := ℝ) n]⟩
  unfold LE at h
  push Not at h
  obtain ⟨j,hj,hjn,hh⟩ := h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  refine ⟨U,hu,LE.refl S U,?_⟩
  apply lt_of_mul_lt_mul_left _ hj'.le
  have hr := (core.exhaustion hu.toBody).ratio hj hjn
  linarith only [hr,mul_lt_mul_of_pos_left (hh.trans (sine.reference hj)) hn']

theorem unrestricted_unit (data : S.Inputs H K)
    (core : S.Core H K) (sine : S.Sine H K) (hu : UnitArea U) (hn : 1 ≤ n) :
    S.Packed n (5/8) (75*(n:ℝ)) U := by
  obtain ⟨V,hv,hvu,hh⟩ := cap core sine hu hn
  exact (S.pack data (c := 5/8) (by norm_num) hv hn hh.le).mono hvu

lemma restore (hu : Body U) (hx : UnitArea X) (hfit : X ⊆ square (side (5/8) E))
    (hle : S.LE n X (normal U)) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/8)) ∧ S.LE n Y U := by
  let c := Real.sqrt (area U)
  have hc : 0 < c := Real.sqrt_pos.mpr hu.pos
  refine ⟨_,hx.toBody.scale hc,?_,?_,?_⟩
  · rw [area_scale hc,hx.unit,mul_one,Real.sq_sqrt hu.pos.le]
  · have hh : c * side (5/8) E = Real.sqrt (5*area U*E/8) := by
      unfold c side
      rw [← Real.sqrt_mul hu.pos.le]
      congr 1
      ring
    rw [← hh]
    exact scale_square hfit hc
  · intro j hj hjn
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
    rw [S.scale hx.toBody hc hj,Real.sq_sqrt hu.pos.le,← S.value_normal hu hj]
    exact hle j hj hjn

theorem physical_window (data : S.Inputs H K) (hu : Body U) (hn : 1 ≤ n)
    (he : area U*S.value U n ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (5*area U*E/8)) ∧ S.LE n Y U := by
  have hw : S.value (normal U) n ≤ E := by rw [S.value_normal hu hn]; exact he
  obtain ⟨X,hx,hfit,hle⟩ := S.pack data (c := 5/8) (by norm_num) (normal_unit hu) hn hw
  exact restore hu hx hfit hle

theorem physical_unrestricted (data : S.Inputs H K)
    (core : S.Core H K) (sine : S.Sine H K) (hu : Body U) (hn : 1 ≤ n) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*n/8)) ∧ S.LE n Y U := by
  obtain ⟨X,hx,hfit,hle⟩ := unrestricted_unit data core sine (normal_unit hu) hn
  rw [show 375*area U*(n:ℝ)/8 = 5*area U*(75*(n:ℝ))/8 by ring]
  exact restore hu hx hfit hle

theorem physical_bundle (data : S.Inputs H K)
    (core : S.Core H K) (sine : S.Sine H K) (hu : Body U) (d k : ℕ) :
    ∃ Y, Body Y ∧ area Y = area U ∧
      Y ⊆ square (Real.sqrt (375*area U*(index d k:ℝ)/8)) ∧
      ∀ j, 1 ≤ j → j ≤ k → S.value Y (index d j) ≤ S.value U (index d j) := by
  obtain ⟨Y,hy,ha,hs,hle⟩ := physical_unrestricted data core sine hu
    (n := index d k) (Nat.succ_pos _)
  exact ⟨Y,hy,ha,hs,fun i _ hik => hle _ (index_bounds hik).1 (index_bounds hik).2⟩

end FlatContainers.Plane.Spectrum

#print axioms FlatContainers.Plane.Spectrum.Core.exhaustion
#print axioms FlatContainers.Plane.Spectrum.Sine.reference
#print axioms FlatContainers.Plane.Spectrum.cap
#print axioms FlatContainers.Plane.Spectrum.physical_window
#print axioms FlatContainers.Plane.Spectrum.physical_unrestricted
#print axioms FlatContainers.Plane.Spectrum.physical_bundle
