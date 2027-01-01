import Gpt.FlatDomainCommon
import Gpt.FlatDomainLineFamily
import Gpt.FlatDomainCylRoll
import Gpt.FlatDomainCylBest

/-!
The first admissible cut controls the horizontal length actually kept.
This uses the layer argument again, now on the truncated measure.
-/
noncomputable section
namespace FlatContainers.Sections.Family.Aperture
open Real MeasureTheory Set Filter Slices
open scoped ENNReal NNReal Topology

variable {N : ℕ} {E t : ℝ} (f : Family) (p : Partition f.B N)

def cost : ℝ := 1+(10/3)/Real.sinh (9/4)^2
def rate : ℝ := cost*13/24

lemma cost_pos : 0 < cost := by unfold cost; positivity
lemma rate_pos : 0 < rate := by unfold rate; exact div_pos (mul_pos cost_pos (by norm_num)) (by norm_num)

lemma smaller : rate < 247/396 := by
  have hh : (10/3)/Real.sinh (9/4)^2 < (5:ℝ)/33 :=
    (div_lt_iff₀ (by linarith only [sinh_bound])).mpr (by linarith only [sinh_bound])
  unfold rate cost
  linarith only [hh]

theorem restricted_bound {A : Set ℝ} (ha : MeasurableSet A)
    (hn : NoCut (mass (f.occupied.restrict A) p.δ)) (he : (N:ℝ) ≤ E/8) :
    (∫ s in A, f.u s ∂f.base)^2 ≤ rate*E := by
  let v := fun s => weight (p.δ s)
  let h := ∫ s in A, f.u s ∂f.base
  have hc : Continuous v := weight_cont.comp p.continuous
  have hw := hc.inv₀ (fun _ => (weight_pos _).ne')
  have hv := f.continuous_integrable hc
  have hr := (f.continuous_integrable hw).1
  have hU : (∫ s in A, f.u s^2*v s ∂f.base) ≤ cost := by
    have hu : (f.occupied.restrict A).real univ ≤ 1 := by
      rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
      exact (measureReal_mono (subset_univ A)).trans f.occupied_univ.le
    have hh := weighted_mass hv.2.1.integrableOn hu hn
    have id := f.integral_occupied (A.indicator v)
    have hs : (fun s => f.u s^2 * A.indicator v s) = A.indicator (fun s => f.u s^2*v s) := by
      funext s
      by_cases h : s ∈ A <;> simp [h]
    rw [hs,integral_indicator ha,integral_indicator ha] at id
    exact id.ge.trans hh
  have hW : (∫ s in A, (v s)⁻¹ ∂f.base) ≤ 13*E/24 := by
    have hh := reciprocal_mass hr (fun _ ht => p.distribution ht)
    apply (setIntegral_le_integral hr (Eventually.of_forall fun s =>
      inv_nonneg.mpr (weight_pos _).le)).trans
    change (∫ s, (v s)⁻¹ ∂f.base) ≤ _
    exact hh.trans (by linarith only [he])
  have hh (s : ℝ) :
      2*h*cost*f.u s ≤ h^2*(f.u s^2*v s)+cost^2*(v s)⁻¹ := by
    apply le_of_mul_le_mul_right _ (show 0 < v s from weight_pos _)
    rw [add_mul,mul_assoc (cost^2),inv_mul_cancel₀ (weight_pos _).ne']
    linarith only [sq_nonneg (h*f.u s*v s-cost)]
  have hi := hv.2.2.integrableOn (s := A)
  have hj := hr.integrableOn (s := A)
  have hz := integral_mono (f.integrable.integrableOn.const_mul (2*h*cost))
    ((hi.const_mul (h^2)).add (hj.const_mul (cost^2))) hh
  simp only [Pi.add_apply] at hz
  rw [integral_const_mul,
    integral_add (hi.const_mul (h^2)) (hj.const_mul (cost^2)),
    integral_const_mul,integral_const_mul] at hz
  simp only [Pi.inv_apply] at hz
  change 2*h*cost*h ≤ _ at hz
  change h^2 ≤ rate*E
  apply le_of_mul_le_mul_right _ cost_pos
  unfold rate
  linarith only [hz,mul_le_mul_of_nonneg_left hU (sq_nonneg h),
    mul_le_mul_of_nonneg_left hW (sq_nonneg cost)]

def before (t : ℝ) := {s | p.δ s < t}

lemma before_meas (t : ℝ) : MeasurableSet (before f p t) :=
  measurableSet_lt p.continuous.measurable measurable_const

theorem first (he : (N:ℝ) ≤ E/8) (hl : rate*E < f.length^2) :
    ∃ t, f.GoodCut p t ∧ (∫ s in before f p t, f.u s ∂f.base)^2 ≤ rate*E := by
  let A := {r : ℝ | 0 < r ∧ 10/3 ≤ mass f.occupied p.δ r * Real.sinh (3*r/2)^2}
  have hA : A.Nonempty := by
    by_contra h
    have hh : NoCut (mass (f.occupied.restrict univ) p.δ) := by
      rw [Measure.restrict_univ]
      exact fun r hr => lt_of_not_ge (fun he' => h ⟨r,hr,he'⟩)
    have h' := restricted_bound f p MeasurableSet.univ hh he
    rw [setIntegral_univ] at h'
    exact hl.not_ge h'
  let t := sInf A
  have h0 : 0 ≤ t := le_csInf hA (fun _ ha => ha.1.le)
  have hb : BddBelow A := ⟨0,fun _ ha => ha.1.le⟩
  have hm : 10/3 ≤ mass f.occupied p.δ t * Real.sinh (3*t/2)^2 := by
    let B := {r : ℝ | 10/3 ≤ mass f.occupied p.δ t * Real.sinh (3*r/2)^2}
    have hc : IsClosed B := isClosed_le continuous_const (by fun_prop)
    have hi : A ⊆ B := by
      intro r hr
      have ht : t ≤ r := csInf_le hb hr
      exact hr.2.trans (mul_le_mul_of_nonneg_right
        (measureReal_mono (fun _ h => ht.trans h)) (sq_nonneg _))
    exact closure_minimal hi hc (csInf_mem_closure hA hb)
  have ht : 0 < t := h0.lt_of_ne (by intro h; rw [← h] at hm; norm_num at hm)
  have hp : 0 < mass f.occupied p.δ t :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm) (sq_nonneg _)
  refine ⟨t,⟨ht,hp,f.mass_lt p ht,hm,f.gap p ht hp⟩,
    restricted_bound f p (before_meas f p t) ?_ he⟩
  intro r hr
  unfold mass
  rw [measureReal_restrict_apply (measurableSet_le measurable_const p.continuous.measurable)]
  rcases lt_or_ge r t with h|h
  · have hh : mass f.occupied p.δ r * Real.sinh (3*r/2)^2 < 10/3 :=
      lt_of_not_ge (fun hh => h.not_ge (csInf_le hb (show r ∈ A from ⟨hr,hh⟩)))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (measureReal_mono inter_subset_left) (sq_nonneg _)) hh
  · have hz : {s | r ≤ p.δ s} ∩ before f p t = ∅ :=
      eq_empty_of_forall_notMem fun _ hs => hs.2.not_ge (h.trans hs.1)
    rw [hz,measureReal_empty,zero_mul]
    norm_num

end FlatContainers.Sections.Family.Aperture
#print axioms FlatContainers.Sections.Family.Aperture.smaller
#print axioms FlatContainers.Sections.Family.Aperture.first
end


/-!
Physical length of the survivor and a macroscopic interval removed by
the first cut. The proof uses all arcs to control a single long gap.
-/
noncomputable section
namespace FlatContainers.Plane.Cylinder.Width
open Real MeasureTheory Set Filter Sections Sections.Family.Aperture
open scoped ENNReal NNReal Topology

variable {U : Region} {a : Bool} {P E t g : ℝ} {hp : 0 < P}
    {N : ℕ} (d : Width U a hp) (p : Partition d.B N)

lemma available {A : Set ℝ} (ha : MeasurableSet A) :
    volume.real (d.clock ⁻¹' A ∩ Ioc 0 P) =
      ∫ s in A, d.u s ∂volume.restrict (Ioc 0 d.B) := by
  have hh := congrArg (fun μ : Measure ℝ => μ.real A) d.plain_map
  rw [withDensity_real_apply_eq_integral d.u_meas.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ _ => ENNReal.ofReal_lt_top) ha.nullMeasurableSet,
    Measure.real,Measure.map_apply d.clock_lip.continuous.measurable ha,
    Measure.restrict_apply (ha.preimage d.clock_lip.continuous.measurable)] at hh
  simp only [ENNReal.toReal_ofReal (d.u_pos _).le] at hh
  exact hh.symm

def start (t : ℝ) (i : ℕ) := d.back (p.edge i + t)

lemma left_of_removed (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioc 0 P)
    (hs : t ≤ p.δ (d.clock x)) :
    ∃ i < N, d.start p t i ≤ x ∧
      ∀ y ∈ Icc (d.start p t i) x, t ≤ p.δ (d.clock y) := by
  obtain ⟨i,hi,hh⟩ := p.cover (d.clock_mem hx)
  rw [p.delta_on hi hh] at hs
  obtain ⟨hl,hr⟩ := le_min_iff.mp hs
  have h₀ : 0 ≤ p.edge i+t := add_nonneg (p.bounds hi.le).1 ht.le
  have h₁ : p.edge i+t ≤ d.clock x := by linarith only [hl]
  have h₂ : d.clock (d.start p t i) = p.edge i+t := by
    rw [start,d.clock_back,max_eq_right h₀,min_eq_right (h₁.trans (d.clock_mem hx).2)]
  refine ⟨i,hi,d.strict.le_iff_le.mp (h₂.trans_le h₁),?_⟩
  rintro y ⟨hy,hz⟩
  have ha := h₂.symm.trans_le (d.strict.monotone hy)
  have hb := d.strict.monotone hz
  have hmem : d.clock y ∈ p.arc i :=
    ⟨by linarith only [ha,ht],hb.trans hh.2⟩
  rw [p.delta_on hi hmem]
  exact le_min (by linarith only [ha]) (by linarith only [hb,hr])

theorem long_gap (ht : 0 < t) (hg : 0 < g) (hp' : Real.sqrt (rate*E) + N*g < P)
    (hl : (∫ s in {s | p.δ s < t}, d.u s ∂volume.restrict (Ioc 0 d.B))^2 ≤ rate*E) :
    ∃ x, 0 ≤ x ∧ x+g ≤ P ∧ ∀ y ∈ Icc x (x+g), t ≤ p.δ (d.clock y) := by
  by_contra! h
  let A := d.clock ⁻¹' {s | p.δ s < t} ∩ Ioc 0 P
  let B (i : ℕ) := Icc (d.start p t i) (d.start p t i+g)
  have h₀ : Ioc 0 P ⊆ A ∪ ⋃ i ∈ Finset.range N, B i := by
    intro x hx
    rcases lt_or_ge (p.δ (d.clock x)) t with hh|hh
    · exact Or.inl ⟨hh,hx⟩
    obtain ⟨i,hi,hs,hh⟩ := d.left_of_removed p ht hx hh
    refine Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hs,?_⟩)
    by_contra! hlt
    obtain ⟨y,hy,hy'⟩ := h (d.start p t i) (d.back_nonneg _) (hlt.le.trans hx.2)
    exact hy'.not_ge (hh y ⟨hy.1,hy.2.trans hlt.le⟩)
  have hf : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_right (by finiteness)
  have hb : volume (⋃ i ∈ Finset.range N, B i) ≠ ⊤ := by
    exact (show IsCompact (⋃ i ∈ Finset.range N, B i) from
      (Finset.range N).finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)).measure_lt_top.ne
  have ha : volume.real A ≤ Real.sqrt (rate*E) := by
    unfold A
    rw [d.available (measurableSet_lt p.continuous.measurable measurable_const)]
    exact le_sqrt_of_sq_le hl
  have hm : volume.real (⋃ i ∈ Finset.range N, B i) ≤ N*g := by
    apply (measureReal_biUnion_finset_le _ _).trans
    simp [B,Real.volume_real_Icc,hg.le]
  have hh := (measureReal_mono h₀ (measure_union_ne_top hf hb)).trans
    ((measureReal_union_le _ _).trans (add_le_add ha hm))
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left hp.le] at hh
  exact hp'.not_ge hh

end FlatContainers.Plane.Cylinder.Width
#print axioms FlatContainers.Plane.Cylinder.Width.long_gap
end


/-!
Select a strip of minimum occupied area in the base period. Its
location is geometric and does not depend on phases or modes.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Deck

open Real MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {c : Deck} {U X : Region} {x g : ℝ}

def land (U : Region) (g x : ℝ) := area (U ∩ strip x (x+g))

lemma land_continuous (hx : Body X) (g : ℝ) : Continuous (land X g) := by
  let μ := volume.restrict X
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict X from rfl,Measure.restrict_apply_univ]
    exact hx.finite.lt_top⟩
  let F (x : ℝ) := (strip x (x+g)).indicator (fun _ => (1:ℝ))
  have he : land X g = fun x => ∫ z, F x z ∂μ := by
    funext x
    unfold F
    rw [integral_indicator (strip_open _ _).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
    change area (X ∩ _) = (volume.restrict X).real _
    rw [measureReal_restrict_apply (strip_open _ _).measurableSet,inter_comm]
    rfl
  rw [he,continuous_iff_continuousAt]
  intro x
  refine tendsto_integral_filter_of_dominated_convergence (F := F)
    (fun _ => (1:ℝ)) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun _ =>
      (measurable_const.indicator (strip_open _ _).measurableSet).aestronglyMeasurable
  · exact Eventually.of_forall fun a => Eventually.of_forall fun z => by
      by_cases h : z ∈ strip a (a+g) <;> simp [F,h]
  · filter_upwards [ae_restrict_of_ae (away x),ae_restrict_of_ae (away (x+g))]
      with z h₁ h₂
    apply tendsto_const_nhds.congr'
    have h₃ : ∀ᶠ a in 𝓝 x, a < z.1 ↔ x < z.1 := by
      rcases lt_or_gt_of_ne h₁ with h|h
      · exact (lt_mem_nhds h).mono fun _ ha => iff_of_false ha.not_gt h.not_gt
      · exact (gt_mem_nhds h).mono fun _ ha => iff_of_true ha h
    have h₄ : ∀ᶠ a in 𝓝 x, z.1 < a+g ↔ z.1 < x+g := by
      have hh : Tendsto (fun a => a+g) (𝓝 x) (𝓝 (x+g)) :=
        (continuous_id.add continuous_const).continuousAt
      rcases lt_or_gt_of_ne h₂ with h|h
      · exact (hh.eventually (lt_mem_nhds h)).mono fun _ ha => iff_of_true ha h
      · exact (hh.eventually (gt_mem_nhds h)).mono fun _ ha => iff_of_false ha.not_gt h.not_gt
    filter_upwards [h₃,h₄] with a ha hb
    simp [F,Set.indicator,strip,ha,hb]

structure Light (U : Region) (P g x : ℝ) : Prop where
  left : 0 ≤ x
  right : x+g ≤ P
  minimal : ∀ y, 0 ≤ y → y+g ≤ P → land U g x ≤ land U g y

lemma land_slit (U : Region) (hx : 0 ≤ x) (hg : x+g ≤ c.P) :
    land (c.slit U 0) g x = land U g x := by
  have hs : strip x (x+g) ⊆ strip 0 (0+c.P) := by
    intro z hz
    rw [zero_add]
    exact ⟨hx.trans_lt hz.1,hz.2.trans_le hg⟩
  rw [land,slit,inter_assoc,inter_eq_self_of_subset_right hs]
  rfl

theorem light_exists (hu : Body (c.slit U 0)) (hg : g ≤ c.P) :
    ∃ x, Light U c.P g x := by
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (sub_nonneg.mpr hg)) (land_continuous hu g).continuousOn
  have hx' := le_sub_iff_add_le.mp hx.2
  refine ⟨x,hx.1,hx',fun y hy hy' => ?_⟩
  rw [← land_slit U hx.1 hx',← land_slit U hy hy']
  exact he ⟨hy,le_sub_iff_add_le.mpr hy'⟩

end FlatContainers.Plane.Roll.Deck
#print axioms FlatContainers.Plane.Roll.Deck.light_exists
end


/-!
For a domain meeting every vertical fibre, the first cut removes
a whole strip as well as a controlled proportion of the area.
It gives a common planar replacement for all phases.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Deck

open Real MeasureTheory Set Filter Sections Slices Cylinder
open scoped ENNReal NNReal Topology Pointwise

variable {U : Region} {x E t g : ℝ} {N : ℕ} (c : Deck)

lemma mass_strip (hu : UnitArea (c.slit U 0)) (d : c.WidthOf U)
    (p : Partition d.B N) (hx : 0 ≤ x) (hx' : x+g ≤ c.P)
    (h : ∀ y ∈ Icc x (x+g), t ≤ p.δ (d.clock y)) :
    land U g x ≤ mass (d.family hu).occupied p.δ t := by
  let A := {s | t ≤ p.δ s}
  have hh : U ∩ strip x (x+g) ⊆ c.slit U 0 ∩ d.chart ⁻¹' A := by
    rintro z ⟨hz,hz'⟩
    have hz₀ : z.1 ∈ Ioo x (x+g) := hz'
    have hm : z.1 ∈ Ioo 0 c.P := ⟨hx.trans_lt hz₀.1,hz₀.2.trans_le hx'⟩
    refine ⟨⟨hz,by rwa [strip,mem_preimage,zero_add]⟩,?_⟩
    change t ≤ p.δ (d.clock (phase c.pos z.1))
    rw [phase_fixed c.pos (Ioo_subset_Ioc_self hm)]
    exact h _ (Ioo_subset_Icc_self hz₀)
  have he := d.occupied hu (show MeasurableSet A from
    measurableSet_le measurable_const p.continuous.measurable)
  exact (measureReal_mono hh (measure_ne_top_of_subset inter_subset_left hu.finite)).trans he.le

theorem wide_unit (ho : c.Opened U) (hu : UnitArea (c.slit U 0)) (ha : c.Across U)
    (hE : 18 ≤ E) (hg : 0 < g) (hp : Real.sqrt (Family.Aperture.rate*E) + E/8*g < c.P) :
    ∃ x b V, 0 ≤ x ∧ x+g ≤ c.P ∧ b ∈ Icc 0 c.P ∧
        Body V ∧ V ⊆ c.slit U b ∧ land U g x ≤ 1 - area V ∧
        ∀ (α : Phase) j, 1 ≤ j → (c.phaseTwist α).eigen U j ≤ E →
          area V * Dirichlet.eigen V j ≤ (1-(1-area V)/100)*(c.phaseTwist α).eigen U j := by
  obtain ⟨d⟩ := c.width_exists ho ha
  have hb : 1 ≤ arcs (max E 18) ∧ (arcs (max E 18):ℝ) ≤ E/8 := by
    rw [max_eq_left hE]
    exact ⟨(arc_bounds hE).1,(arc_bounds hE).2.2⟩
  obtain ⟨p,hp'⟩ := (d.family hu).quantiles hb.1
  have hn := hb.2
  have he : 0 < E := lt_of_lt_of_le (by norm_num) hE
  have h₀ : Family.Aperture.rate*E < (d.family hu).length^2 := by
    rw [d.period hu,← Real.sqrt_lt (mul_nonneg Family.Aperture.rate_pos.le he.le) c.pos.le]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hp
  obtain ⟨t,ht,hs⟩ := Family.Aperture.first (d.family hu) p hn h₀
  obtain ⟨x,hx,hx',hh⟩ := d.long_gap p ht.positive hg
    (lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right hn hg.le) _) hp) hs
  obtain ⟨b,hb,hz⟩ := find_seam d p hu ht
  refine ⟨x,b,c.slit (kept d p t) b,hx,hx',hb,c.valid (kept_body d p ho hu ht) hb,
    fun _ h => ⟨h.1.1,h.2⟩,?_,?_⟩
  · rw [kept_area d p ho hu t hb,sub_sub_cancel]
    exact c.mass_strip hu d p hx hx' hh
  · intro α j hj hj'
    exact (c.phaseTwist α).gain_at (c.phase_open ho α) hu d p
      hp' ht hb hz hj hj'

theorem lower_unit (ho : c.Opened U) (hu : UnitArea (c.slit U 0)) (ha : c.Across U)
    (hE : 18 ≤ E) (hg : 0 < g) (hp : Real.sqrt (Family.Aperture.rate*E) + E/8*g < c.P) :
    ∃ x, 0 ≤ x ∧ x+g ≤ c.P ∧ ∀ j, 1 ≤ j → c.eigen U j ≤ E →
      Aperture.best j ≤ (1-land U g x/100)*c.eigen U j := by
  obtain ⟨x,_,V,hx,hx',_,hv,_,h,h'⟩ := c.wide_unit ho hu ha hE hg hp
  refine ⟨x,hx,hx',fun j hj he => ?_⟩
  have hl := (Aperture.lower hv hj).trans (h' ⟨c.γ,c.unit⟩ j hj he)
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith only [h]) ((c.compact ho).nonneg _))

end FlatContainers.Plane.Roll.Deck
#print axioms FlatContainers.Plane.Roll.Deck.wide_unit
#print axioms FlatContainers.Plane.Roll.Deck.lower_unit
