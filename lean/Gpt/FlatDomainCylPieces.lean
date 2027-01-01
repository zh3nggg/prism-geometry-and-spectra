import Gpt.FlatDomainCylTrace

/-!
For each equal-mass arc the localized sine-hyperbolic factor gives a
genuine planar test on a subset of that arc. The first-level estimate
is used only on the opened plane, with its ordinary Euclidean gradient.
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
variable {c : Deck} {U S : Region} {N : ℕ}

namespace Weight

def periodic {φ : Point → ℝ} (h : PositiveLip φ) (hp : Function.Periodic φ c.step) : Weight c :=
  ⟨φ,hp,h.1.choose,h.1.choose_spec,h.2.1,h.2.2.choose,h.2.2.choose_spec⟩

lemma lip_pos (f : Weight c) : PositiveLip f.w := ⟨⟨_,f.lip⟩,f.nonneg,_,f.bound⟩

lemma point_grad (f : Weight c) (u : c.space U) (i : Fin 2) :
    ⇑(c.grad U (f.act U u) i) =ᵐ[volume]
      fun x => f.w x • c.grad U u i x + D (axes i) f.w x • u.val x := by
  rw [f.rule]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [f.scheme.bounded.act (c.grad U u i),(f.scheme.bounded_D i).act u.val]
    with x hx hy
  rw [Pi.add_apply,Weight.wave,Weight.slope,hx,hy]

lemma local_norm {f g : Weight c} (hs : MeasurableSet S) (he : g.w = S.indicator f.w)
    (u : c.space U) :
    ‖g.wave u.val‖^2 = ∫ x in S, ‖f.wave u.val x‖^2 := by
  rw [wave_norm,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [g.scheme.bounded.act u.val,f.scheme.bounded.act u.val] with x hx hy
  unfold wave
  rw [hx,he]
  by_cases h : x ∈ S <;> simp [hy,h]

lemma local_gradient {f g : Weight c} (hs : MeasurableSet S) (he : g.w = S.indicator f.w)
    (u : c.space U) :
    ‖c.grad U (g.act U u)‖^2 =
      ∑ i, ∫ x in S, ‖c.grad U (f.act U u) i x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [wave_norm,← integral_indicator hs]
  apply integral_congr_ae
  have hd : D (axes i) g.w =ᵐ[volume] S.indicator (D (axes i) f.w) := by
    have hl := g.lip_pos
    rw [he] at hl ⊢
    exact f.lip_pos.derivative hl volume _
  filter_upwards [g.point_grad u i,f.point_grad u i,hd] with x hx hy hz
  rw [hx,hz,he]
  by_cases h : x ∈ S <;> simp [hy,h]

lemma change_weight (f : Weight c) {r : Point → ℝ} (h : f.w = r) :
    Bound volume f.scheme.C r := h ▸ f.scheme.bounded

lemma wave_change (f : Weight c) {r : Point → ℝ} (h : f.w = r) :
    (f.change_weight h).mul ℂ = f.wave := by
  subst r
  rfl

lemma eta_damp {f : Weight c} (u : c.space U)
    {r : Point → ℝ} {a : Family} {p : Partition a.B N} (h : f.w = eta p ∘ r)
    (t : Trace a r u.val (c.grad U u))
    (v : Trace a r (f.wave u.val) (c.grad U (f.act U u))) :
    a.Test (damp p t.n) v.q := by
  have hh := t.damped (p := p) (f.change_weight h) (g' := c.grad U (f.act U u))
  rw [f.wave_change h] at hh
  exact hh v

lemma eta_integral {f : Weight c} (u : H)
    {r : Point → ℝ} {a : Family} {p : Partition a.B N} (h : f.w = eta p ∘ r)
    {n : ℝ → ℝ} (t : Slice a r u n) :
    (∫ s, damp p n s ∂a.base) = ‖f.wave u‖^2 := by
  rw [← f.wave_change h]
  exact t.weighted (p := p) (f.change_weight h)

lemma eta_piece {f g : Weight c} (u : c.space U)
    {r : Point → ℝ} {a : Family} {p : Partition a.B N} (h : f.w = eta p ∘ r)
    {n : ℝ → ℝ} (t : Slice a r u.val n) {A : Set ℝ} (hm : MeasurableSet A)
    (he : g.w = (r ⁻¹' A).indicator f.w) :
    (∫ s in A, damp p n s ∂a.base) = ‖g.wave u.val‖^2 := by
  have hh := t.dampMass (p := p) (f.change_weight h) hm
  rw [f.wave_change h] at hh
  exact hh.trans (Weight.local_norm (f := f) (g := g) (hm.preimage t.chart) he u).symm

lemma chi_second {f : Weight c} (u : H)
    {r : Point → ℝ} {a : Family} {p : Partition a.B N} {z : ℝ} (h : f.w = (χ z ∘ axis p) ∘ r)
    {n : ℝ → ℝ} (t : Slice a r u n) :
    moment (a.push p n) z 2 = ‖f.wave u‖^2 := by
  rw [← f.wave_change h]
  exact t.second (p := p) (z := z) (f.change_weight h)

lemma chi_fourth {f : Weight c} (u : H)
    {r : Point → ℝ} {a : Family} {p : Partition a.B N} {z : ℝ} (h : f.w = (χ z ∘ axis p) ∘ r)
    {n : ℝ → ℝ} (t : Slice a r u n) :
    moment (a.push p n) z 4 = ‖f.wave (f.wave u)‖^2 := by
  rw [← f.wave_change h]
  exact t.fourth (p := p) (z := z) (f.change_weight h)

end Weight

variable (d : c.WidthOf U)

lemma chart_per : Function.Periodic d.chart c.step := by
  intro x
  change d.clock (phase c.pos (x.1+c.P)) = d.clock (phase c.pos x.1)
  exact congrArg d.clock (by simpa using phase_shift c.pos x.1 1)

lemma chart_seam (y : ℝ) : d.chart (0,y) = d.B := by
  have ht := phase_shift c.pos 0 1
  have hh : phase c.pos c.P = phase c.pos 0 := by simpa using ht
  change d.clock (phase c.pos 0) = d.clock c.P
  rw [← hh,phase_fixed c.pos ⟨c.pos,le_rfl⟩]

def eta_weight (p : Partition d.B N) : Weight c :=
  Weight.periodic (d.circle.weight p) (fun x => congrArg (eta p) (chart_per d x))

lemma eta_zero (p : Partition d.B N) (y : ℝ) : (eta_weight d p).w (0,y) = 0 := by
  have hh : p.δ d.B = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hj : i+1 ≤ N := Finset.mem_range.mp hi
    exact max_eq_right ((min_le_right _ _).trans (sub_nonpos.mpr (p.bounds hj).2))
  change Real.sinh (3*p.δ (d.chart (0,y))/2) = 0
  rw [chart_seam d,hh]
  simp

def restricted (p : Partition d.B N) {i : ℕ} (hi : i < N) : Weight c :=
  Weight.periodic (d.circle.piece p hi) (by
    intro x
    by_cases h : d.chart x ∈ p.arc i <;> simp [indicator,chart_per d x,h])

lemma subpiece (p : Partition d.B N) {i : ℕ} (hi : i < N) :
    (restricted d p hi).w = (d.chart ⁻¹' p.arc i).indicator (eta_weight d p).w := rfl

set_option maxHeartbeats 300000 in
theorem arc_compare (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (p : Partition d.B N) (u : c.space U) (i : ℕ) (f g : Weight c)
    (hf : f.w = eta p ∘ d.chart) (h0 : ∀ y, f.w (0,y) = 0)
    (hg : g.w = (d.chart ⁻¹' p.arc i).indicator f.w) :
    18.15*(∫ s in p.arc i, damp p (trace d ho hu u).n s ∂(d.family hu).base) ≤
      (d.family hu).occupied.real (p.arc i)*
        (∫ s in p.arc i, (trace d ho hu (f.act U u)).q s ∂(d.family hu).base) := by
  let S := d.chart ⁻¹' p.arc i
  let V := c.slit U 0 ∩ {x | 0 < g.w x}
  have he : g.w = S.indicator f.w := hg
  have hz (y : ℝ) : g.w (0,y) = 0 := by
    rw [he]
    by_cases h : (0,y) ∈ S
    · rw [indicator_of_mem h]; exact h0 y
    · rw [indicator_of_notMem h]
  have hv : V ⊆ c.slit U 0 ∩ S := by
    rintro x ⟨hx,hx'⟩
    refine ⟨hx,?_⟩
    by_contra hn
    have hn' : 0 < g.w x := hx'
    rw [he,indicator_of_notMem hn] at hn'
    exact lt_irrefl _ hn'
  have hr : Regular V := hu.toBody.toRegular.subset inter_subset_left
    (hu.opens.inter (isOpen_lt continuous_const g.lip.continuous))
  have hm : MeasurableSet (p.arc i) := measurableSet_Ioc
  have ha := hm.preimage d.chart_meas
  have hl : area V ≤ (d.family hu).occupied.real (p.arc i) := by
    rw [← d.occupied hu hm]
    exact measureReal_mono hv (measure_ne_top_of_subset inter_subset_left hu.finite)
  have hw := Dirichlet.fk Dirichlet.first hr
    (g.out (show (0:ℝ) ∈ Icc 0 c.P from ⟨le_rfl,c.pos.le⟩) hz Subset.rfl u)
  rw [Weight.out_norm,Weight.out_grad] at hw
  have h₁ : (∫ s in p.arc i, damp p (trace d ho hu u).n s ∂(d.family hu).base) =
      ‖g.wave u.val‖^2 :=
    Weight.eta_piece (U := U) (a := d.family hu) (r := d.chart)
      (p := p) (f := f) (g := g) u hf (trace d ho hu u).slice hm he
  have h₂ : (∫ s in p.arc i, (trace d ho hu (f.act U u)).q s ∂(d.family hu).base) =
      ‖c.grad U (g.act U u)‖^2 :=
    ((trace d ho hu (f.act U u)).localEnergy _ hm).trans
      (Weight.local_gradient (f := f) (g := g) ha he u).symm
  rw [h₁,h₂]
  exact hw.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))

theorem pieces (ho : c.Opened U) (hu : UnitArea (c.slit U 0))
    (p : Partition d.B N) (u : c.space U) (f : Weight c) (hf : f.w = eta p ∘ d.chart) :
    (d.family hu).Pieces p (damp p (trace d ho hu u).n)
      (trace d ho hu (f.act U u)).q := by
  have he : f.w = (eta_weight d p).w := hf
  intro i hi
  exact arc_compare d ho hu p u i f (restricted d p hi) hf
    (by rw [he]; exact eta_zero d p) (by rw [he]; exact subpiece d p hi)

end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.pieces
