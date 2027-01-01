import Gpt.FlatDomainCylCore
import Gpt.FlatDomainSobLipschitz
import Gpt.FlatDomainSobIMS

/-!
A periodic Lipschitz multiplier preserves the cylinder test closure.
The approximants come from Euclidean convolution before restriction.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
open Sob.Mollify
variable {c : Deck} {U : Region} {p q : State}
    {φ : Point → ℝ} {M : ℝ} {a b : ℝ}

lemma per_D (hp : Function.Periodic φ c.step) (v : Point) :
    Function.Periodic (D v φ) c.step := by
  intro x
  have he : (fun y => φ (y+c.step)) = φ := funext hp
  rw [D,D,← fderiv_comp_add_right c.step,he]

lemma commute_tile (h : Bound volume M φ) (hp : Function.Periodic φ c.step) (u : H) :
    c.tile (h.mul ℂ u) = h.mul ℂ (c.tile u) := by
  have h' : ∀ᵐ x ∂volume, h.mul ℂ u (x-c.step) = φ (x-c.step) • u (x-c.step) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-c.step)).quasiMeasurePreserving.ae (h.act u)
  apply Lp.ext
  filter_upwards [h.act u,h.act (c.tile u),c.tile_ae u,c.tile_ae (h.mul ℂ u),h']
    with x hx hy ht hs ho
  have he : φ (x-c.step) = φ x := by simpa using (hp (x-c.step)).symm
  rw [hs,hy,hx,ho,ht,he,smul_add,mul_smul_comm]

def jet (h : Bound volume M φ) (k : ∀ i, Bound volume M (D (axes i) φ)) (p : State) :=
  h.lift (ψ := fun i => D (axes i) φ) k p

lemma commute_clip (a b : ℝ) (h : Bound volume M φ) (k : ∀ i, Bound volume M (D (axes i) φ))
    (p : State) : transfer (clip a b) (jet h k p) = jet h k (transfer (clip a b) p) := by
  refine Prod.ext ((selector a b).commute h p.1) (PiLp.ext ?_)
  intro i
  change clip a b (h.mul ℂ (p.2 i) + (k i).mul ℂ p.1) =
    h.mul ℂ (clip a b (p.2 i)) + (k i).mul ℂ (clip a b p.1)
  exact (map_add _ _ _).trans (congrArg₂ (· + ·)
    ((selector a b).commute h _) ((selector a b).commute (k i) _))

lemma commute_lift (h : Bound volume M φ) (k : ∀ i, Bound volume M (D (axes i) φ))
    (hp : Function.Periodic φ c.step) (p : State) :
    transfer c.tile (jet h k p) = jet h k (transfer c.tile p) := by
  refine Prod.ext (commute_tile h hp _) (PiLp.ext ?_)
  intro i
  change c.tile (h.mul ℂ (p.2 i) + (k i).mul ℂ p.1) =
    h.mul ℂ (c.tile (p.2 i)) + (k i).mul ℂ (c.tile p.1)
  rw [map_add,commute_tile h hp,commute_tile _ (per_D hp _)]

lemma closed_lift (h : Bound volume M φ) (k : ∀ i, Bound volume M (D (axes i) φ))
    (hp : Function.Periodic φ c.step) (hd : ContDiff ℝ ∞ φ) (hm : p ∈ c.closed U) :
    jet h k p ∈ c.closed U := by
  have hc : Continuous (jet h k) :=
    h.continuous_lift (ψ := fun i => D (axes i) φ) k
  refine closure_minimal (s := (c.tests U : Set State))
    (t := jet h k ⁻¹' (c.closed U : Set State)) ?_
      ((c.tests U).isClosed_topologicalClosure.preimage hc) hm
  rintro x ⟨hx,y,hy,he⟩
  apply c.includes
  refine ⟨by rw [commute_clip,hx],jet h k y,
    h.test_lift k hd inter_subset_left hy,?_⟩
  rw [commute_lift h k hp,he,commute_clip]

structure Weight (c : Deck) where
  w : Point → ℝ
  per : Function.Periodic w c.step
  L : ℝ≥0
  lip : LipschitzWith L w
  nonneg : ∀ x, 0 ≤ w x
  C : ℝ
  bound : ∀ x, |w x| ≤ C

namespace Weight
variable (f : Weight c)

def scheme : Scheme volume axes (univ : Region) univ f.w (fun i => D (axes i) f.w) := by
  refine ⟨fun m => safe volume f.L (balls Point m) f.w,max f.C (f.L:ℝ),
    f.L.coe_nonneg.trans (le_max_right _ _),
    fun m => smooth volume _ (lowered_lip _ f.lip).continuous,
    fun m => subset_univ _,fun m x =>
      (safe_bound volume _ f.L f.bound x).trans (le_max_left _ _),
    ?_,Eventually.of_forall (value volume f.lip f.nonneg),?_⟩
  · intro m i x
    have hh : ‖axes i‖ = 1 := by fin_cases i <;> simp [axes,Prod.norm_def]
    rw [D,← Real.norm_eq_abs]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (le_max_right _ _)
    rw [hh,mul_one]
    exact safe_grad volume _ f.lip x
  · intro i
    filter_upwards [derivative (μ := volume) f.lip f.nonneg] with x hx
    have hc : Continuous (fun T : Point →L[ℝ] ℝ => T (axes i)) :=
      continuous_id'.clm_apply continuous_const
    exact (hc.tendsto _).comp hx

lemma approx_per (m : ℕ) : Function.Periodic (f.scheme.F m) c.step := by
  intro x
  unfold scheme safe Sob.Mollify.average
  apply integral_congr_ae
  filter_upwards with y
  simp only [lowered,show x+c.step-y=x-y+c.step by abel,f.per (x-y)]

def lift : State → State := jet f.scheme.bounded f.scheme.bounded_D

def wave := f.scheme.bounded.mul ℂ

def slope (i : Fin 2) := (f.scheme.bounded_D i).mul ℂ

lemma continuous_lift : Continuous f.lift :=
  f.scheme.bounded.continuous_lift f.scheme.bounded_D

theorem preserves (hm : p ∈ c.closed U) : f.lift p ∈ c.closed U := by
  let t (m : ℕ) := jet (f.scheme.uniform m) (f.scheme.uniform_D m) p
  have hh (m : ℕ) : t m ∈ c.closed U :=
    closed_lift _ _ (f.approx_per m) (f.scheme.smooth m) hm
  have ht : Tendsto t atTop (𝓝 (f.lift p)) := by
    refine (Bound.limit f.scheme.uniform f.scheme.bounded f.scheme.value p.1).prodMk_nhds ?_
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr ?_)
    intro i
    exact (Bound.limit f.scheme.uniform f.scheme.bounded f.scheme.value (p.2 i)).add
      (Bound.limit (fun m => f.scheme.uniform_D m i)
        (f.scheme.bounded_D i) (f.scheme.derivative i) p.1)
  exact (c.tests U).isClosed_topologicalClosure.mem_of_tendsto ht (Eventually.of_forall hh)

end Weight
end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.Weight.preserves
end


/-!
Opening a periodic multiplier at any slit where it vanishes. Restrict
the scalar, including its directional derivatives, before applying
the zero-boundary product theorem in the plane.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Dirichlet Prism.ShapeGap.Transport
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

namespace Deck
variable {c : Deck} {U V : Region} {p q : State}
    {φ φ' : Point → ℝ} {M M' : ℝ} {b : ℝ}

lemma band_mul (h : Bound volume M φ) (k : Bound volume M' φ')
    (he : φ' = (strip b (b+c.P)).indicator φ) (u : H) :
    clip b (b+c.P) (h.mul ℂ u) = k.mul ℂ u := by
  apply Lp.ext
  filter_upwards [clip_ae b (b+c.P) (h.mul ℂ u),h.act u,k.act u,band_ae b (b+c.P)]
    with x hx hy hz hi
  by_cases hh : x ∈ band b (b+c.P)
  · rw [hx,indicator_of_mem hh,hy,hz,he,indicator_of_mem (hi.mp hh)]
  · rw [hx,hz,he,indicator_of_notMem hh,indicator_of_notMem (mt hi.mpr hh),zero_smul]

lemma subrange (p : State) (hb : b ∈ Icc 0 c.P) :
    transfer (clip b (b+c.P)) (transfer (clip 0 (c.P+c.P)) p) =
      transfer (clip b (b+c.P)) p := by
  have hh (u : H) : clip b (b+c.P) (clip 0 (c.P+c.P) u) = clip b (b+c.P) u := by
    apply Lp.ext
    filter_upwards [clip_ae b (b+c.P) (clip 0 (c.P+c.P) u),clip_ae 0 (c.P+c.P) u,
      clip_ae b (b+c.P) u] with x hx hy hz
    by_cases h : x ∈ band b (b+c.P)
    · have h' : x ∈ band 0 (c.P+c.P) :=
        ⟨hb.1.trans_lt h.1,h.2.trans (add_le_add_left hb.2 _)⟩
      rw [hx,hz,indicator_of_mem h,indicator_of_mem h,hy,indicator_of_mem h']
    · rw [hx,hz,indicator_of_notMem h,indicator_of_notMem h]
  exact Prod.ext (hh _) (PiLp.ext fun _ => hh _)

namespace Weight
variable (f : Weight c)

def single (b : ℝ) := (strip b (b+c.P)).indicator f.w

lemma single_nonneg (b : ℝ) (x : Point) : 0 ≤ f.single b x := by
  by_cases h : x ∈ strip b (b+c.P)
  · simpa only [single,indicator_of_mem h] using f.nonneg x
  · simp [single,h]

lemma single_bound (b : ℝ) (x : Point) : |f.single b x| ≤ f.C := by
  by_cases h : x ∈ strip b (b+c.P)
  · simpa only [single,indicator_of_mem h] using f.bound x
  · simpa only [single,indicator_of_notMem h,abs_zero] using (abs_nonneg _).trans (f.bound x)

lemma single_lip (hz : ∀ y, f.w (b,y) = 0) : LipschitzWith f.L (f.single b) := by
  let T (x : Point) : Point := (min (max x.1 b) (b+c.P),x.2)
  have ht : LipschitzWith 1 T := by
    have h : LipschitzWith 1 (@Prod.fst ℝ ℝ) := LipschitzWith.prod_fst
    simpa only [max_self] using
      ((h.max_const b).min_const (b+c.P)).prodMk (LipschitzWith.prod_snd (α := ℝ) (β := ℝ))
  have he : f.single b = f.w ∘ T := by
    funext x
    by_cases hi : x ∈ strip b (b+c.P)
    · unfold single
      rw [indicator_of_mem hi,Function.comp_apply]
      simp only [T,max_eq_left hi.1.le,min_eq_left hi.2.le]
    · rw [single,indicator_of_notMem hi,Function.comp_apply]
      by_cases hl : x.1 ≤ b
      · simp only [T,max_eq_right hl,min_eq_left (le_add_of_nonneg_right c.pos.le),hz]
      · have hh : b+c.P ≤ x.1 := le_of_not_gt fun h => hi ⟨lt_of_not_ge hl,h⟩
        have h₀ : f.w (b+c.P,x.2) = 0 := by
          simpa [step,hz] using f.per (b,x.2)
        simp only [T,max_eq_left (le_of_not_ge hl),min_eq_right hh,h₀]
  rw [he]
  simpa only [mul_one] using f.lip.comp ht

lemma single_D (b : ℝ) (i : Fin 2) :
    D (axes i) (f.single b) = (strip b (b+c.P)).indicator (D (axes i) f.w) := by
  funext x
  by_cases h : x ∈ strip b (b+c.P)
  · have hh : f.single b =ᶠ[𝓝 x] f.w := by
      filter_upwards [(strip_open _ _).mem_nhds h] with z hz
      exact indicator_of_mem hz _
    rw [indicator_of_mem h,D,D,hh.fderiv_eq]
  · have hh : IsLocalMin (f.single b) x := by
      filter_upwards with z
      simpa only [single,indicator_of_notMem h] using f.single_nonneg b z
    rw [indicator_of_notMem h,D,hh.fderiv_eq_zero]
    rfl

lemma single_eq (s : Scheme volume axes U V (f.single b) (fun i => D (axes i) (f.single b)))
    (q : State) : transfer (clip b (b+c.P)) (f.lift q) = jet s.bounded s.bounded_D q := by
  refine Prod.ext (band_mul f.scheme.bounded s.bounded rfl q.1) (PiLp.ext ?_)
  intro i
  change clip b (b+c.P) (f.scheme.bounded.mul ℂ (q.2 i) +
    (f.scheme.bounded_D i).mul ℂ q.1) =
    s.bounded.mul ℂ (q.2 i) + (s.bounded_D i).mul ℂ q.1
  rw [map_add,band_mul f.scheme.bounded s.bounded rfl,
    band_mul (f.scheme.bounded_D i) (s.bounded_D i) (f.single_D b i)]

theorem opened (hb : b ∈ Icc 0 c.P) (hz : ∀ y, f.w (b,y) = 0)
    (hv : c.slit U b ∩ {x | 0 < f.w x} ⊆ V) (hp : p ∈ c.closed U) :
    transfer (c.chart b) (f.lift p) ∈ Sob.graph ℂ volume axes V := by
  have h : U ∩ {x | 0 < f.single b x} ⊆ V := by
    rintro x ⟨hx,hx'⟩
    change 0 < (strip b (b+c.P)).indicator f.w x at hx'
    by_cases hi : x ∈ strip b (b+c.P)
    · rw [indicator_of_mem hi] at hx'
      exact hv ⟨⟨hx,hi⟩,hx'⟩
    · simp [hi] at hx'
  obtain ⟨s⟩ := Sob.Mollify.exists_scheme volume axes (f.single_lip hz)
    (f.single_nonneg b) (f.single_bound b) h
  have hc := (transfer (c.chart b)).continuous.comp f.continuous_lift
  refine closure_minimal (s := (c.tests U : Set State))
    (t := (transfer (c.chart b) ∘ f.lift) ⁻¹' (Sob.graph ℂ volume axes V : Set State))
    ?_ ((Sob.test ℂ volume axes V).isClosed_topologicalClosure.preimage hc) hp
  rintro r ⟨_,q,hq,he⟩
  change transfer (clip b (b+c.P)) (transfer c.tile (f.lift r)) ∈ Sob.graph ℂ volume axes V
  have hx : transfer c.tile (f.lift r) = transfer (clip 0 (c.P+c.P)) (f.lift q) := by
    rw [lift,commute_lift _ _ f.per,he,commute_clip]
  rw [hx,subrange _ hb,f.single_eq s]
  exact s.closed (Sob.test_le hq)

end Weight
end Deck
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.Weight.opened
