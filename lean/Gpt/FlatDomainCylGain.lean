import Gpt.FlatDomainCylPieces
import Gpt.FlatDomainCylResolve

/-!
Use a single family of arcs and a single slit for every spectral
prefix. The energy identities hold on whole trial spaces.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open FlatContainers.Plane.Cylinder Sections Sections.Family Metric
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable {c : Deck} {U V : Region} {N j : ℕ} {t b : ℝ}

namespace Weight
variable (f : Weight c) (B : (c.form U).Flag j)

def F : Coeff j →ₗ[ℂ] c.space U := (f.act U).comp B.B

def column : Coeff j →L[ℂ] H :=
  ((c.space U).subtype.comp (f.F B)).toContinuousLinearMap

def gradient : Coeff j →L[ℂ] K :=
  ((c.grad U).comp (f.F B)).toContinuousLinearMap

def doubled : Coeff j →ₗ[ℂ] H :=
  (c.space U).subtype.comp ((f.act U).comp (f.F B))

lemma weak_energy (x : Coeff j) :
    ‖f.gradient B x‖^2 =
    (⟪B.basis (diag (prefixV (c.eigen U) j) x),f.doubled B x⟫_ℂ).re +
      f.price (B.B x).val := by
  refine (f.ims (B.B x)).trans ?_
  have h := B.weak x (f.act U (f.act U (B.B x)))
  exact congrArg (fun z : ℂ => z.re + f.price (B.B x).val) h

lemma weighted_energy (x : Coeff j) :
    ‖f.gradient B x‖^2 =
    (⟪f.column B (diag (prefixV (c.eigen U) j) x),f.column B x⟫_ℂ).re +
      f.price (B.B x).val := by
  let y := diag (prefixV (c.eigen U) j) x
  have he : ⟪f.column B y,f.column B x⟫_ℂ = ⟪B.basis y,f.doubled B x⟫_ℂ :=
    f.scheme.bounded.self (B.B y).val (f.wave (B.B x).val)
  exact (f.weak_energy B x).trans (congrArg (fun z : ℂ => z.re + f.price (B.B x).val) he.symm)

lemma overlap (x : Coeff j) :
    (⟪B.basis x,f.doubled B x⟫_ℂ).re = ‖f.wave (B.B x).val‖^2 := by
  have he := f.scheme.bounded.self (B.B x).val (f.wave (B.B x).val)
  exact (congrArg Complex.re he.symm).trans
    (inner_self_eq_norm_sq (𝕜 := ℂ) (f.wave (B.B x).val))

lemma eta_price {r : Point → ℝ} {a : Family} (hd : Reciprocal volume axes a r)
    {p : Partition a.B N} (h : f.w = eta p ∘ r)
    {u : H} {n : ℝ → ℝ} (t : Slice a r u n) :
    f.price u = ∫ s, a.cost n s * (1+(axis p s:ℝ)) ∂a.base := by
  unfold price
  rw [h]
  exact t.eta_cost (p := p) (d := 2)
    (ψ := fun i : Fin 2 => D (axes i) (eta p ∘ r)) (hd.eta_slope p)

lemma chi_price {r : Point → ℝ} {a : Family} (hd : Reciprocal volume axes a r)
    {p : Partition a.B N} {z : ℝ} (hz : 0 < z) (h : f.w = (χ z ∘ axis p) ∘ r)
    {u : H} {n q : ℝ → ℝ} (t : Slice a r u n) (ht : a.Test n q) :
    f.price u = derivative (a.push p (a.cost n)) z := by
  unfold price
  rw [h]
  exact t.chi_cost (p := p) (z := z) (d := 2)
    (ψ := fun i : Fin 2 => D (axes i) ((χ z ∘ axis p) ∘ r)) ht (hd.chi_slope p hz)

end Weight

variable (d : c.WidthOf U) (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (p : Partition d.B N) (B : (c.form U).Flag j)

set_option maxHeartbeats 350000 in
def buildModes (d : c.WidthOf U) (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (p : Partition d.B N) (B : (c.form U).Flag j)
    (f : Weight c) (hf : f.w = eta p ∘ d.chart) :
    Modes (d.family hu) p (prefixV (c.eigen U) j) H K where
  basis := B.basis
  eta := f.column B
  grad := f.gradient B
  n := fun x => (trace d ho hu (B.B x)).n
  q := fun x => (trace d ho hu (B.B x)).q
  r := fun x => (trace d ho hu (f.F B x)).q
  original := fun x => (trace d ho hu (B.B x)).test
  weighted := fun x => Weight.eta_damp (U := U) (a := d.family hu) (r := d.chart)
      (p := p) (f := f) (B.B x) hf
    (trace d ho hu (B.B x)) (trace d ho hu (f.F B x))
  fk := fun x => pieces d ho hu p (B.B x) f hf
  mass := fun x => (trace d ho hu (B.B x)).slice.total.trans
    (congrArg (fun r : ℝ => r^2) (B.ortho x))
  energy := fun x => (trace d ho hu (B.B x)).energy.trans (B.energy x)
  eta_mass := fun x => Weight.eta_integral (a := d.family hu) (r := d.chart)
      (p := p) (f := f) (B.B x).val hf
    (trace d ho hu (B.B x)).slice
  eta_energy := fun x => (trace d ho hu (f.F B x)).energy
  ims := fun x => (f.weighted_energy B x).trans
    (congrArg (fun z : ℝ =>
      (⟪f.column B (diag (prefixV (c.eigen U) j) x),f.column B x⟫_ℂ).re + z)
      (f.eta_price (d.reciprocal hu) (p := p) hf (trace d ho hu (B.B x)).slice))

def modes (d : c.WidthOf U) (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (p : Partition d.B N) (B : (c.form U).Flag j) :
    Modes (d.family hu) p (prefixV (c.eigen U) j) H K :=
  buildModes d ho hu p B (eta_weight d p) rfl

def cutter (ht : 0 < t) : Weight c :=
  Weight.periodic (d.circle.truncation p (levelZ_pos ht))
    (fun x => congrArg (χ (levelZ t) ∘ axis p) (chart_per d x))

set_option maxHeartbeats 350000 in
def buildCut (ht : 0 < t) (f : Weight c)
    (hf : f.w = (χ (levelZ t) ∘ axis p) ∘ d.chart) (hb : b ∈ Icc 0 c.P)
    (hz : ∀ y, f.w (b,y) = 0)
    (hv : c.slit U b ∩ {x | 0 < f.w x} ⊆ V) :
    Cut (modes d ho hu p B) (Dirichlet.form V) (levelZ t) where
  R := (f.out hb hz hv).comp B.B
  Z := f.doubled B
  overlap := fun x => (f.overlap B x).trans
    (f.out_norm hb hz hv (B.B x)).symm
  second := fun x => (Weight.chi_second (a := d.family hu) (r := d.chart)
      (p := p) (z := levelZ t) (f := f)
    (B.B x).val hf (trace d ho hu (B.B x)).slice).trans (f.out_norm hb hz hv (B.B x)).symm
  fourth := fun x => Weight.chi_fourth (a := d.family hu) (r := d.chart)
      (p := p) (z := levelZ t) (f := f)
    (B.B x).val hf (trace d ho hu (B.B x)).slice
  ims := fun x => (f.out_grad hb hz hv (B.B x)).trans
    ((f.weak_energy B x).trans
      (congrArg (fun z : ℝ =>
        (⟪B.basis (diag (prefixV (c.eigen U) j) x),f.doubled B x⟫_ℂ).re + z)
        (f.chi_price (d.reciprocal hu) (p := p) (levelZ_pos ht) hf
          (trace d ho hu (B.B x)).slice (trace d ho hu (B.B x)).test)))

def cut (ht : 0 < t) (hb : b ∈ Icc 0 c.P)
    (hz : ∀ y, (cutter d p ht).w (b,y) = 0)
    (hv : c.slit U b ∩ {x | 0 < (cutter d p ht).w x} ⊆ V) :
    Cut (modes d ho hu p B) (Dirichlet.form V) (levelZ t) :=
  buildCut d ho hu p B ht (cutter d p ht) rfl hb hz hv

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.modes
#print axioms FlatContainers.Plane.Roll.Deck.cut
end


/-!
Select a vertical slit inside the common gap. Area is counted on the
original period, while test functions are opened at the selected slit.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open FlatContainers.Plane.Cylinder Sections Sections.Family Metric
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable {c : Deck} {U : Region} {N : ℕ} {t b : ℝ}
    (d : c.WidthOf U) (p : Partition d.B N)

def kept (t : ℝ) := U ∩ d.chart ⁻¹' {s | p.δ s < t}

lemma kept_open (ho : c.Opened U) (t : ℝ) : IsOpen (kept d p t) :=
  ho.opens.inter ((d.circle.delta p).continuous.isOpen_preimage _ isOpen_Iio)

lemma kept_per (ho : c.Opened U) (t : ℝ) : c.Periodic (kept d p t) := by
  intro x
  simp only [kept,mem_inter_iff,mem_preimage,ho.per x,chart_per d x]

lemma kept_zero (hu : UnitArea (c.slit U 0)) (t : ℝ) :
    c.slit (kept d p t) 0 = (d.fold hu).survivor p t := by
  change (U ∩ _) ∩ strip 0 (0+c.P) = (U ∩ strip 0 (0+c.P)) ∩ _
  rw [inter_right_comm]
  rfl

lemma kept_body (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (ht : (d.family hu).GoodCut p t) : c.Opened (kept d p t) := by
  refine ⟨kept_open d p ho t,kept_per d p ho t,?_⟩
  rw [kept_zero d p hu]
  exact (d.fold hu).body hu.toBody ht

lemma kept_area (ho : c.Opened U) (hu : UnitArea (c.slit U 0)) (t : ℝ)
    (hb : b ∈ Icc 0 c.P) :
    area (c.slit (kept d p t) b) = 1 - mass (d.family hu).occupied p.δ t := by
  rw [c.area_slit (kept_open d p ho t).measurableSet (kept_per d p ho t) hb,kept_zero d p hu]
  exact (d.fold hu).area_survivor

lemma find_seam (hu : UnitArea (c.slit U 0)) (ht : (d.family hu).GoodCut p t) :
    ∃ b ∈ Icc 0 c.P, ∀ y, (cutter d p ht.positive).w (b,y) = 0 := by
  obtain ⟨i,hi,hl,hcut⟩ := ht.interval
  let s := p.edge i+t
  have hs : s ∈ Ioo 0 d.B :=
    ⟨add_pos_of_nonneg_of_pos (p.bounds hi.le).1 ht.positive,
      hl.trans ((sub_lt_self _ ht.positive).trans_le (p.bounds hi).2)⟩
  obtain ⟨l,hb,he⟩ := d.onto (Ioo_subset_Icc_self hs)
  have h0 : 0 < l := d.strict.lt_iff_lt.mp (by rw [d.clock_zero,he]; exact hs.1)
  refine ⟨l,hb,fun y => ?_⟩
  have hh : d.chart (l,y) = s := by
    change d.clock (phase c.pos l) = _
    rw [phase_fixed c.pos ⟨h0,hb.2⟩,he]
  refine le_antisymm (le_of_not_gt fun h => ?_) ((cutter d p ht.positive).nonneg _)
  have hr := surviving p ht.positive (d.chart (l,y)) h
  rw [hh] at hr
  exact hr.not_ge (hcut _ ⟨le_rfl,hl.le⟩)

lemma included (ht : 0 < t) (b : ℝ) :
    c.slit U b ∩ {x | 0 < (cutter d p ht).w x} ⊆ c.slit (kept d p t) b :=
  fun x hx => ⟨⟨hx.1.1,surviving p ht (d.chart x) hx.2⟩,hx.1.2⟩

theorem target (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (ht : (d.family hu).GoodCut p t) (n : ℕ) :
    ∃ V, Body V ∧ area V = 1 - mass (d.family hu).occupied p.δ t ∧
      Compatible (d.family hu) p t (Dirichlet.form V) (c.eigen U) n := by
  obtain ⟨b,hb,hz⟩ := find_seam d p hu ht
  refine ⟨_,c.valid (kept_body d p ho hu ht) hb,kept_area d p ho hu t hb,?_⟩
  intro j _ _
  obtain ⟨B,_⟩ := c.initial ho j
  exact ⟨modes d ho hu p B,⟨cut d ho hu p B ht.positive hb hz (included d p ht.positive b)⟩⟩

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.target
end


/-!
For E between 16 and 18, the cut selected for the capped energy 18
still uses only two arcs. The planar ground-state bound then removes
the cap from every spectral prefix.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open FlatContainers.Plane.Cylinder Sections Sections.Family Metric
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
open Slices

variable {E : ℝ} {U : Region} {n : ℕ} (c : Deck)

lemma capped_common (f : Family) (hE : 16 ≤ E) (hh : price E ≤ f.length^2) :
    ∃ p : Partition f.B (arcs (max E 18)), f.EqualMass p ∧ ∃ t, f.GoodCut p t := by
  rcases le_total 18 E with he|he
  · rw [max_eq_left he]
    exact f.common he hh
  rw [max_eq_right he]
  obtain ⟨p,hp⟩ := f.quantiles (arc_bounds (by norm_num : (18:ℝ) ≤ 18)).1
  have hc : ∃ t : ℝ, 0 < t ∧ 10/3 ≤ mass f.occupied p.δ t * Real.sinh (3*t/2)^2 := by
    by_contra! h
    obtain ⟨u,w,hu,hu',hw,hcs⟩ := f.layers p h
    have h₂ : (arcs 18 : ℝ) ≤ 2 := by
      exact_mod_cast (show arcs 18 ≤ 2 from Nat.ceil_le.mpr (by norm_num))
    have hw' : w ≤ 13*E/24 := by linarith only [hw,hE,h₂]
    have hl : (10/3)/Real.sinh (9/4)^2 < (5:ℝ)/33 :=
      (div_lt_iff₀ (by linarith only [sinh_bound])).mpr (by linarith only [sinh_bound])
    have hu'' : u < 38/33 := by linarith only [hu',hl]
    unfold price at hh
    linarith only [hh,hcs,mul_le_mul_of_nonneg_left hw' hu,
      mul_lt_mul_of_pos_right hu'' (show 0 < E by linarith)]
  obtain ⟨t,ht,hm⟩ := hc
  have hpos : 0 < mass f.occupied p.δ t :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm) (sq_nonneg _)
  exact ⟨p,hp,t,ht,hpos,f.mass_lt p ht,hm,f.gap p ht hpos⟩

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.capped_common
end

/-!
Select the slit independently of the unitary line phase. This gives
one planar comparison for the low part of every phase at once.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open FlatContainers.Plane.Cylinder Sections Sections.Family Metric
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

abbrev Phase := {z : ℂ // ‖z‖ = 1}

namespace Deck
open Slices

variable (c : Deck) {U : Region} {j : ℕ} {E t b : ℝ}

def phaseTwist (α : Phase) : Deck := ⟨c.P,c.pos,α.val,α.property⟩

lemma phase_open (ho : c.Opened U) (α : Phase) : (c.phaseTwist α).Opened U :=
  ⟨ho.opens,ho.per,ho.base⟩

lemma gain_at (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (d : c.WidthOf U) (p : Partition d.B (arcs (max E 18)))
    (hp' : (d.family hu).EqualMass p) (ht : (d.family hu).GoodCut p t)
    (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (cutter d p ht.positive).w (b,y) = 0)
    (hj : 1 ≤ j) (he : c.eigen U j ≤ E) :
    area (c.slit (kept d p t) b) * Dirichlet.eigen (c.slit (kept d p t) b) j ≤
      (1-(1-area (c.slit (kept d p t) b))/100)*c.eigen U j := by
  let V := c.slit (kept d p t) b
  have hv : Body V := c.valid (kept_body d p ho hu ht) hb
  have hv' : area V = 1 - mass (d.family hu).occupied p.δ t := kept_area d p ho hu t hb
  let m := mass (d.family hu).occupied p.δ t
  have hm : 0 < m := ht.removed
  obtain ⟨B,_⟩ := c.initial ho j
  let R := cut d ho hu p B ht.positive hb hz (included d p ht.positive b)
  have hμ : max (c.eigen U j) 18 ≤ max E 18 :=
    max_le_max he le_rfl
  have hcol (i : Fin j) :
      0 ≤ prefixV (c.eigen U) j i ∧ prefixV (c.eigen U) j i ≤ max (c.eigen U j) 18 :=
    ⟨(c.compact ho).nonneg _,((c.compact ho).ordered i.isLt).trans (le_max_left _ _)⟩
  have h := (R.compare (le_max_right E 18) hp' (le_max_right (c.eigen U j) 18)
    hμ hcol (levelZ_pos ht.positive) ht.survives ht.cost).2.2
  change (1-m)*Dirichlet.eigen V j ≤ (1-m/100)*max (c.eigen U j) 18 at h
  have hmin : 18 ≤ c.eigen U j := by
    by_contra! hh
    rw [max_eq_right hh.le] at h
    have hf := (Dirichlet.first V hv).trans (mul_le_mul_of_nonneg_left
      (Dirichlet.ordered hv hj) hv.pos.le)
    rw [hv'] at hf
    change 18.15 ≤ (1-m)*Dirichlet.eigen V j at hf
    linarith only [hf,h,hm]
  change area V * Dirichlet.eigen V j ≤ (1-(1-area V)/100)*c.eigen U j
  rw [hv',sub_sub_cancel]
  rwa [max_eq_left hmin] at h

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.gain_at
