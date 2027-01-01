import Gpt.FlatDomainEqualMass

/-!
The common level and the geometric gap, without taking any layer bound,
Hölder estimate or positive-width gap as an assumption.
-/
noncomputable section
namespace FlatContainers.Sections.Family
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

variable (f : Family) {N : ℕ} {E : ℝ}

lemma period_square {v : ℝ → ℝ} (hc : Continuous v) (hv : ∀ s, 1 ≤ v s) :
    f.length^2 ≤ (∫ s, v s ∂f.occupied) * (∫ s, (v s)⁻¹ ∂f.base) := by
  let U := ∫ s, v s ∂f.occupied
  let W := ∫ s, (v s)⁻¹ ∂f.base
  let h := f.length
  have hp (s : ℝ) : 0 < v s := zero_lt_one.trans_le (hv s)
  have hi := f.continuous_integrable hc
  have hj := (f.continuous_integrable (hc.inv₀ (fun s => (hp s).ne'))).1
  have hU : 0 < U := by
    have hu := integral_mono (μ := f.occupied) (integrable_const (1:ℝ)) hi.2.1 hv
    rw [integral_const, f.occupied_univ, one_smul] at hu
    exact zero_lt_one.trans_le hu
  have hh (s : ℝ) :
      2*h*U*f.u s ≤ h^2*(f.u s^2*v s)+U^2*(v s)⁻¹ := by
    apply le_of_mul_le_mul_right _ (hp s)
    rw [add_mul,mul_assoc (U^2),inv_mul_cancel₀ (hp s).ne']
    linarith only [sq_nonneg (h*f.u s*v s-U)]
  have he := integral_mono (f.integrable.const_mul (2*h*U))
    ((hi.2.2.const_mul (h^2)).add (hj.const_mul (U^2))) hh
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,
    integral_add (hi.2.2.const_mul (h^2)) (hj.const_mul (U^2)),
    integral_const_mul,integral_const_mul,← f.integral_occupied v] at he
  change 2*h*U*h ≤ h^2*U+U^2*W at he
  change h^2 ≤ U*W
  apply le_of_mul_le_mul_right _ hU
  linarith only [he]

lemma layers (p : Partition f.B (Slices.arcs E)) :
    Slices.LayerInput E f.length (mass f.occupied p.δ) := by
  intro hn
  have hv : Continuous (fun s => weight (p.δ s)) := weight_cont.comp p.continuous
  have hw := hv.inv₀ (fun _ => (weight_pos _).ne')
  exact ⟨_,_,integral_nonneg (fun _ => (weight_pos _).le),
    weighted_mass (f.continuous_integrable hv).2.1 f.occupied_univ.le hn,
    reciprocal_mass (f.continuous_integrable hw).1 (fun _ ht => p.distribution ht),
    f.period_square hv (fun _ => weight_one _)⟩

lemma gap (p : Partition f.B N) {t : ℝ} (ht : 0 < t)
    (hm : 0 < mass f.occupied p.δ t) :
    ∃ i < N, p.edge i+t < p.edge (i+1)-t ∧
      ∀ s ∈ Icc (p.edge i+t) (p.edge (i+1)-t), t ≤ p.δ s := by
  have ha : f.occupied ≪ f.base := withDensity_absolutelyContinuous _ _
  let F := (Finset.range N).image (fun i => p.edge i+t)
  have hf : f.occupied (F : Set ℝ) = 0 := by
    apply ha
    rw [base,Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono_null inter_subset_left (F.finite_toSet.measure_zero (μ := volume))
  have he : ∃ s ∈ Ioc 0 f.B, t ≤ p.δ s ∧ s ∉ F := by
    by_contra! h
    have hsub : {s | t ≤ p.δ s} ⊆ (F : Set ℝ) ∪ (Ioc 0 f.B)ᶜ := by
      intro s hs
      exact or_iff_not_imp_right.mpr fun hs' => h s (not_not.mp hs') hs
    have hz : f.occupied (Ioc 0 f.B)ᶜ = 0 := ha (by simp [base])
    have ha' := measure_mono_null hsub (measure_union_null hf hz)
    unfold mass at hm
    simp [measureReal_def,ha'] at hm
  obtain ⟨s,hs,hh,hf'⟩ := he
  obtain ⟨i,hi,his⟩ := p.cover hs
  rw [p.delta_on hi his] at hh
  have hne : s ≠ p.edge i+t := fun heq =>
    hf' (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,heq.symm⟩)
  obtain ⟨hl,hr⟩ := le_min_iff.mp hh
  have hsl : p.edge i+t < s := lt_of_le_of_ne (by linarith only [hl]) (Ne.symm hne)
  refine ⟨i,hi,by linarith only [hsl,hr],?_⟩
  rintro r ⟨hr₁,hr₂⟩
  have hri : r ∈ p.arc i :=
    ⟨by linarith only [hr₁,ht],by linarith only [hr₂,ht]⟩
  rw [p.delta_on hi hri]
  exact le_min (by linarith only [hr₁]) (by linarith only [hr₂])

structure GoodCut (p : Partition f.B N) (t : ℝ) : Prop where
  positive : 0 < t
  removed : 0 < mass f.occupied p.δ t
  survives : mass f.occupied p.δ t < 1
  cost : 10/3 ≤ mass f.occupied p.δ t * Real.sinh (3*t/2)^2
  interval : ∃ i < N, p.edge i+t < p.edge (i+1)-t ∧
    ∀ s ∈ Icc (p.edge i+t) (p.edge (i+1)-t), t ≤ p.δ s

theorem common (hE : 18 ≤ E) (hh : Slices.price E ≤ f.length^2) :
    ∃ p : Partition f.B (Slices.arcs E), f.EqualMass p ∧ ∃ t, f.GoodCut p t := by
  obtain ⟨p,hp⟩ := f.quantiles (Slices.arc_bounds hE).1
  obtain ⟨t,ht,hm⟩ := Slices.exists_cut hE hh _ (f.layers p)
  have hpos : 0 < mass f.occupied p.δ t :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm) (sq_nonneg _)
  exact ⟨p,hp,t,ht,hpos,f.mass_lt p ht,hm,f.gap p ht hpos⟩

end FlatContainers.Sections.Family
