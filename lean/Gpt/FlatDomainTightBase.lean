import Gpt.FlatDomainTightAttain

/-!
The layer bound is strict when no cut is admissible. In particular
the full-period condition allows equality at the exact cost.
-/
noncomputable section
namespace FlatContainers.Sections.Family.Aperture
open Real MeasureTheory Set Filter Slices
open scoped ENNReal NNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {δ : X → ℝ} {r : ℝ}

lemma strict_tail (hn : Slices.NoCut (mass μ δ)) (hr : 1 < r) :
    μ.real {x | r ≤ weight (δ x)} <
      ((10/3)/Real.sinh (9/4)^2)*r^(-2:ℝ) := by
  let t := 3/2 + 2/3*Real.log r
  have hr₀ := zero_lt_one.trans hr
  have hlog := Real.log_pos hr
  have ht : 0 < t := by unfold t; positivity
  have hm : μ.real {x | r ≤ weight (δ x)} ≤ mass μ δ t :=
    measureReal_mono (fun _ hx => large_weight hr hx)
  have he := sinh_growth hlog.le
  rw [Real.exp_log hr₀,show 9/4+Real.log r = 3*t/2 by unfold t; ring] at he
  have hs : 0 < Real.sinh (9/4) := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by norm_num)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hr₀ hs).le he 2)
    (show 0 ≤ mass μ δ t from measureReal_nonneg)
  have hh := hq.trans_lt (hn t ht)
  rw [Real.rpow_neg hr₀.le,Real.rpow_two,← div_eq_mul_inv]
  refine hm.trans_lt ((lt_div_iff₀ (by positivity)).mpr
    ((lt_div_iff₀ (by positivity)).mpr ?_))
  linarith only [hh]

lemma strict_mass (hi : Integrable (fun x => weight (δ x)) μ)
    (hu : μ.real univ ≤ 1) (hn : Slices.NoCut (mass μ δ)) :
    (∫ x, weight (δ x) ∂μ) < 1+(10/3)/Real.sinh (9/4)^2 := by
  let f (r : ℝ) := μ.real {x | r ≤ weight (δ x)}
  let C := (10/3)/Real.sinh (9/4)^2
  rw [hi.integral_eq_integral_meas_le (Eventually.of_forall fun x => (weight_pos (δ x)).le)]
  change (∫ r in Ioi (0:ℝ), f r) < 1+C
  by_cases hf : IntegrableOn f (Ioi 0)
  · have hf' := hf.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
    rw [← intervalIntegral.integral_interval_add_Ioi hf hf',
      intervalIntegral.integral_of_le zero_le_one]
    apply add_lt_add_of_le_of_lt
    · have h₀ : (∫ _ : ℝ in Ioc 0 1, (1:ℝ)) = 1 := by simp
      refine le_trans ?_ h₀.le
      exact setIntegral_mono_on (hf.mono_set Ioc_subset_Ioi_self) (by simp)
        measurableSet_Ioc fun _ _ => (measureReal_mono (subset_univ _)).trans hu
    · have hi' := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
        (by norm_num : (0:ℝ) < 1)
      have h : ∀ᵐ r ∂volume.restrict (Ioi (1:ℝ)), f r < C*r^(-2:ℝ) :=
        (ae_restrict_mem measurableSet_Ioi).mono (fun _ hr => strict_tail hn hr)
      have h' : f ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun r => C*r^(-2:ℝ)) :=
        h.mono (fun _ hr => hr.le)
      have hs : (∫ r in Ioi (1:ℝ), f r) < ∫ r in Ioi (1:ℝ), C*r^(-2:ℝ) := by
        apply lt_of_le_of_ne (integral_mono_ae hf' (hi'.const_mul C) h')
        intro he
        have ha := (integral_eq_iff_of_ae_le hf' (hi'.const_mul C) h').mp he
        have : (ae (volume.restrict (Ioi (1:ℝ)))).NeBot :=
          ae_neBot.mpr (by simp)
        obtain ⟨r,hr,hr'⟩ := (h.and ha).exists
        exact hr.ne hr'
      refine hs.trans_eq ?_
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      norm_num
  · rw [integral_undef hf]
    unfold C
    positivity

variable {N : ℕ} (f : Family) (p : Partition f.B N)

theorem exact_cut (hn : 1 ≤ N) (hl : rate*(8*N) ≤ f.length^2) :
    ∃ t, f.GoodCut p t := by
  have hc : ∃ t, 0 < t ∧ 10/3 ≤ mass f.occupied p.δ t * Real.sinh (3*t/2)^2 := by
    by_contra! h
    let v := fun s => weight (p.δ s)
    have hv : Continuous v := weight_cont.comp p.continuous
    have hw := hv.inv₀ (fun _ => (weight_pos _).ne')
    have h₁ : ∫ s, v s ∂f.occupied < cost :=
      strict_mass (f.continuous_integrable hv).2.1 f.occupied_univ.le h
    have h₂ : (∫ s, (v s)⁻¹ ∂f.base) ≤ 2*(N:ℝ)*(3/2+2/3) :=
      reciprocal_mass (f.continuous_integrable hw).1 (fun _ ht => p.distribution ht)
    have h₃ : 0 ≤ ∫ s, v s ∂f.occupied := integral_nonneg (fun _ => (weight_pos _).le)
    have h₄ : 0 < (N:ℝ) := by exact_mod_cast hn
    have h₅ := (f.period_square hv (fun _ => weight_one _)).trans
      (mul_le_mul_of_nonneg_left h₂ h₃)
    unfold rate at hl
    linarith only [h₅,hl,mul_lt_mul_of_pos_right h₁ h₄]
  obtain ⟨t,ht,hm⟩ := hc
  have hpos : 0 < mass f.occupied p.δ t :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm) (sq_nonneg _)
  exact ⟨t,ht,hpos,f.mass_lt p ht,hm,f.gap p ht hpos⟩

end FlatContainers.Sections.Family.Aperture
#print axioms FlatContainers.Sections.Family.Aperture.strict_mass
#print axioms FlatContainers.Sections.Family.Aperture.exact_cut
end


/-!
The cut price and the cost of the square are different integers
times the same constant. This module records the planar cost.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Quota

open Real MeasureTheory Set Sections Slices Dirichlet Envelope
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {P E F V : ℝ} {n j d : ℕ}

def room (E : ℝ) : ℝ := Footprint.allowance (Footprint.quota E)

theorem planar (hu : Body U) (hn : 1 ≤ n) (he : area U*eigen U n ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (area U*room E)) ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  obtain ⟨Y,hy,ha,hs,h⟩ := endpoint hu hn he
  refine ⟨Y,hy,ha,hs,?_⟩
  rcases h with h|h
  · exact fun i hi _ => (h i hi).le
  · exact fun i hi hin => (h i hi hin).le

theorem planar_all (hu : Body U) (hn : 1 ≤ n) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (area U*room (TwoShapes.high n))) ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen Y i ≤ eigen U i := by
  obtain ⟨X,hx,ha,he,hc⟩ := Deck.cap hu hn
  obtain ⟨Y,hy,hv,hs,h⟩ := planar hx hn he
  rw [ha] at hs
  exact ⟨Y,hy,hv.trans ha,hs,fun i hi hin => (h i hi hin).trans (hc i hi hin)⟩

lemma scalar_upper (V E : ℝ) (hn : 1 ≤ n) :
    Dirichlet.Order.upper univ V n (Iic E) =
      Dirichlet.Order.upper (square (Real.sqrt (V*room E))) V n (Iic E) := by
  refine Dirichlet.Order.transport hn (IsLowerSet.Iic E) ?_
  rintro X hx rfl he
  exact planar hx hn he

lemma scalar_all (V : ℝ) (hn : 1 ≤ n) :
    Dirichlet.Order.upper univ V n univ =
      Dirichlet.Order.upper (square (Real.sqrt (V*room (TwoShapes.high n)))) V n univ := by
  refine Dirichlet.Order.transport hn isLowerSet_univ ?_
  rintro X hx rfl _
  exact planar_all hx hn

lemma vector_upper (V E : ℝ) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    Dirichlet.Vector.upperSet d univ V j (Iic E) =
      Dirichlet.Vector.upperSet d (square (Real.sqrt (V*room E))) V j (Iic E) := by
  rw [Vector.bridge hd hj,Vector.bridge hd hj,
    scalar_upper V E (show 1 ≤ index d j from Nat.succ_pos _)]

lemma vector_all (V : ℝ) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    Dirichlet.Vector.upperSet d univ V j univ =
      Dirichlet.Vector.upperSet d (square (Real.sqrt (V*room (TwoShapes.high (index d j))))) V j univ := by
  rw [Vector.bridge hd hj,Vector.bridge hd hj,
    scalar_all V (show 1 ≤ index d j from Nat.succ_pos _)]

end FlatContainers.Plane.Roll.Quota
#print axioms FlatContainers.Plane.Roll.Quota.planar
#print axioms FlatContainers.Plane.Roll.Quota.planar_all
#print axioms FlatContainers.Plane.Roll.Quota.vector_upper
#print axioms FlatContainers.Plane.Roll.Quota.vector_all
