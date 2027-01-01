import Gpt.FlatDomainFKFirst
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Gpt.FlatDomainSobLipschitz

/-!
Scalar modes on the open unit square. The wave orthogonality identity
is obtained by integrating the cosine sum and difference, including
the zero difference frequency.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Box
open Real MeasureTheory Set Filter Variational Sob Metric Envelope
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {p q : ℕ × ℕ} {m n j : ℕ} {k : Fin 2}

def freq (n : ℕ) := (n:ℝ)*π
def tone (n : ℕ) (t : ℝ) := sin (freq n*t)
def field (p : ℕ × ℕ) (z : Point) := 2*tone p.1 z.1*tone p.2 z.2
def price (p : ℕ × ℕ) := π^2*((p.1:ℝ)^2+(p.2:ℝ)^2)

lemma cosine {r : ℝ} (hr : r ≠ 0) (hs : sin r = 0) :
    (∫ x in Ioo (0:ℝ) 1, cos (r*x)) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left Real.cos hr,integral_cos]
  simp [hs]

lemma freq_pos (hm : 1 ≤ m) : 0 < freq m := by
  have hh : 0 < m := hm
  unfold freq
  positivity

lemma cross (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ x in Ioo (0:ℝ) 1, tone m x * tone n x) = if m = n then 1/2 else 0 := by
  have h (x : ℝ) : 2*(tone m x * tone n x) =
      cos ((freq m - freq n)*x) - cos ((freq m + freq n)*x) := by
    rw [← mul_assoc,tone,tone,two_mul_sin_mul_sin,sub_mul,add_mul]
  have hi (r : ℝ) : IntegrableOn (fun x => cos (r*x)) (Ioo (0:ℝ) 1) :=
    ((show Continuous (fun x => cos (r*x)) by fun_prop).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have he : 2 * (∫ x in Ioo (0:ℝ) 1, tone m x * tone n x) =
      (∫ x in Ioo (0:ℝ) 1, cos ((freq m - freq n)*x)) := by
    rw [← integral_const_mul]
    simp_rw [h]
    rw [integral_sub (hi _) (hi _),cosine (add_pos (freq_pos hm) (freq_pos hn)).ne',
      sub_zero]
    rw [sin_add,freq,freq,sin_nat_mul_pi,sin_nat_mul_pi]
    ring
  by_cases hh : m = n
  · subst n
    simp [Real.volume_real_Ioo] at he
    rw [ite_eq_left rfl]
    linarith
  · have hd : freq m - freq n ≠ 0 := by
      intro h
      have he := mul_right_cancel₀ pi_ne_zero (show (m:ℝ)*π = (n:ℝ)*π from sub_eq_zero.mp h)
      exact hh (by exact_mod_cast he)
    have hs : sin (freq m - freq n) = 0 := by
      rw [sin_sub,freq,freq,sin_nat_mul_pi,sin_nat_mul_pi]
      ring
    rw [cosine hd hs] at he
    rw [ite_eq_right hh]
    linarith

def positive (p : ℕ × ℕ) := 1 ≤ p.1 ∧ 1 ≤ p.2

lemma planar_orth (hp : positive p) (hq : positive q) :
    (∫ z in square 1, field p z * field q z) = if p = q then 1 else 0 := by
  have he (z : Point) : field p z * field q z =
      4*((tone p.1 z.1*tone q.1 z.1)*(tone p.2 z.2*tone q.2 z.2)) := by
    unfold field
    ring
  simp_rw [he]
  rw [integral_const_mul]
  change 4*(∫ z, (tone p.1 z.1*tone q.1 z.1)*(tone p.2 z.2*tone q.2 z.2)
    ∂((volume : Measure ℝ).prod volume).restrict (Ioo 0 1 ×ˢ Ioo 0 1)) = _
  rw [← Measure.prod_restrict,integral_prod_mul (fun x => tone p.1 x*tone q.1 x)
    (fun x => tone p.2 x*tone q.2 x),cross hp.1 hq.1,cross hp.2 hq.2]
  by_cases h : p.1 = q.1
  · by_cases h' : p.2 = q.2
    · rw [ite_eq_left h,ite_eq_left h',ite_eq_left (Prod.ext h h')]
      norm_num
    · have hne : p ≠ q := fun he => h' (congrArg Prod.snd he)
      simp [h',hne]
  · have hne : p ≠ q := fun he => h (congrArg Prod.fst he)
    simp [h,hne]

end FlatContainers.Plane.Dirichlet.Box
#print axioms FlatContainers.Plane.Dirichlet.Box.planar_orth
end


/-!
The square boundary belongs to the complement. Clamping both
coordinates gives a Lipschitz zero extension, including at the four
corners. The positive and negative parts enter the graph separately
through support-preserving smooth multiplier schemes.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Box
open Real MeasureTheory Set Filter Variational Sob Metric Envelope
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {p q : ℕ × ℕ} {m n j : ℕ} {k : Fin 2}

def clip (x : ℝ) := min (max x 0) 1

def ext (p : ℕ × ℕ) (z : Point) := field p (clip z.1,clip z.2)

lemma clip_lip : LipschitzWith 1 clip :=
  (LipschitzWith.id.max_const 0).min_const 1

lemma clip_on {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) : clip x = x := by
  rw [clip,max_eq_left h.1.le,min_eq_left h.2.le]

lemma tone_off {x : ℝ} (h : x ∉ Ioo (0:ℝ) 1) (n : ℕ) : tone n (clip x) = 0 := by
  by_cases hx : x ≤ 0
  · simp [tone,clip,max_eq_right hx]
  have h1 : 1 ≤ x := le_of_not_gt (fun hl => h ⟨lt_of_not_ge hx,hl⟩)
  simp [tone,clip,min_eq_right (h1.trans (le_max_left _ _)),freq]

lemma ext_on {z : Point} (h : z ∈ square 1) : ext p z = field p z := by
  rw [ext,clip_on h.1,clip_on h.2]

lemma ext_off {z : Point} (h : z ∉ square 1) : ext p z = 0 := by
  by_cases hx : z.1 ∈ Ioo (0:ℝ) 1
  · have hy : z.2 ∉ Ioo (0:ℝ) 1 := fun hh => h ⟨hx,hh⟩
    simp [ext,field,tone_off hy]
  · simp [ext,field,tone_off hx]

lemma ext_lip (p : ℕ × ℕ) : ∃ L, LipschitzWith L (ext p) := by
  let f (z : Point) := freq p.1*clip z.1
  let g (z : Point) := freq p.2*clip z.2
  have hf : LipschitzWith (‖freq p.1‖₊* (1*1)) f :=
    (lipschitzWith_smul (β := ℝ) (freq p.1)).comp (clip_lip.comp LipschitzWith.prod_fst)
  have hg : LipschitzWith (‖freq p.2‖₊* (1*1)) g :=
    (lipschitzWith_smul (β := ℝ) (freq p.2)).comp (clip_lip.comp LipschitzWith.prod_snd)
  have he : ext p = (cos ∘ (f-g)) - (cos ∘ (f+g)) := by
    funext z
    exact two_mul_sin_mul_sin (f z) (g z)
  rw [he]
  exact ⟨_,(lipschitzWith_cos.comp (hf.sub hg)).sub (lipschitzWith_cos.comp (hf.add hg))⟩

lemma ext_bound (p : ℕ × ℕ) (z : Point) : |ext p z| ≤ 2 := by
  unfold ext field tone
  rw [two_mul_sin_mul_sin]
  exact (abs_sub _ _).trans (by linarith [abs_cos_le_one (freq p.1*clip z.1-freq p.2*clip z.2),abs_cos_le_one (freq p.1*clip z.1+freq p.2*clip z.2)])

lemma plateau :
    ∃ v : Domain univ, ∀ᵐ z ∂volume, z ∈ square 1 → v.val z = 1 := by
  let b : ContDiffBump (0:Point) := ⟨1,2,by norm_num,by norm_num⟩
  let f (z : Point) := b z • (1:ℂ)
  have hf : ContDiff ℝ ∞ f := b.contDiff.smul contDiff_const
  have hc : HasCompactSupport f := b.hasCompactSupport.smul_right
  obtain ⟨t,ht,he,_⟩ := test_of_smooth volume axes hf hc (subset_univ _)
  let v : Domain univ := ⟨t.1,dom_iff.mpr ⟨_,test_le ht⟩⟩
  refine ⟨v,?_⟩
  filter_upwards [he] with z hz hs
  have hh : z ∈ closedBall (0:Point) b.rIn := by
    rw [mem_closedBall,Prod.dist_eq]
    change max (dist z.1 0) (dist z.2 0) ≤ 1
    rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos hs.1.1,abs_of_pos hs.2.1]
    exact max_le hs.1.2.le hs.2.2.le
  change t.1 z = 1
  rw [hz]
  change b z • (1:ℂ) = 1
  rw [b.one_of_mem_closedBall hh,one_smul]

lemma positive_lift {L : ℝ≥0} {f : Point → ℝ} (hl : LipschitzWith L f)
    (hp : ∀ z, 0 ≤ f z) (hb : ∀ z, |f z| ≤ 2)
    (hz : ∀ z, z ∉ square 1 → f z = 0) :
    ∃ v : Domain (square 1), ∀ᵐ z ∂volume, v.val z = (f z : ℂ) := by
  obtain ⟨s⟩ := Mollify.exists_scheme volume axes hl hp hb
    (show (univ : Set Point) ∩ {z | 0 < f z} ⊆ square 1 by
      intro z h
      by_contra hn
      exact (show 0 < f z from h.2).ne' (hz z hn))
  obtain ⟨b,hb⟩ := plateau
  refine ⟨s.restrict ℂ b,?_⟩
  filter_upwards [s.bounded.act b.val,hb] with z he hh
  change s.bounded.mul ℂ b.val z = (f z : ℂ)
  rw [he]
  by_cases h : z ∈ square 1
  · rw [hh h,RCLike.real_smul_eq_coe_mul,mul_one]
    rfl
  · simp [hz z h]

lemma wave_exists (p : ℕ × ℕ) :
    ∃ v : Domain (square 1), ∀ᵐ z ∂volume, v.val z = (ext p z : ℂ) := by
  obtain ⟨L,hL⟩ := ext_lip p
  have h (x : ℝ) (hx : |x| ≤ 2) : |max x 0| ≤ 2 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (le_abs_self _) hx) (by norm_num)
  obtain ⟨u,hu⟩ := positive_lift (hL.max_const 0) (fun _ => le_max_right _ _)
    (fun z => h _ (ext_bound p z)) (fun _ hz => by simp [ext_off hz])
  obtain ⟨v,hv⟩ := positive_lift (hL.neg.max_const 0) (fun _ => le_max_right _ _)
    (fun z => h _ (by simpa using ext_bound p z)) (fun _ hz => by simp [ext_off hz])
  refine ⟨u-v,?_⟩
  filter_upwards [hu,hv,Lp.coeFn_sub u.val v.val] with z h1 h2 h3
  change (u.val-v.val) z = _
  rw [h3,Pi.sub_apply,h1,h2]
  rcases le_total (ext p z) 0 with h|h
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

def wave (p : ℕ × ℕ) := (wave_exists p).choose

lemma wave_ae (p : ℕ × ℕ) : ∀ᵐ z ∂volume, (wave p).val z = (ext p z : ℂ) :=
  (wave_exists p).choose_spec

end FlatContainers.Plane.Dirichlet.Box
#print axioms FlatContainers.Plane.Dirichlet.Box.wave_exists
end


/-!
The scalar sine product extends smoothly across the boundary of the
square. The extension solves the ordinary Laplace equation everywhere.
Only the values on the open square are needed for the graph vector.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Box
open Real MeasureTheory Set Filter Variational Sob Metric Envelope
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {p q : ℕ × ℕ} {m n j : ℕ} {k : Fin 2}

lemma tone_smooth (n : ℕ) : ContDiff ℝ ∞ (tone n) := by
  unfold tone
  fun_prop

lemma smooth (p : ℕ × ℕ) : ContDiff ℝ ∞ (field p) :=
  (contDiff_const.mul ((tone_smooth p.1).comp contDiff_fst)).mul
    ((tone_smooth p.2).comp contDiff_snd)

def cosine_slope (n : ℕ) (x : ℝ) := cos (freq n*x)*freq n

lemma tone_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => tone n (x+t)) (cosine_slope n x) 0 := by
  have hh := ((((hasDerivAt_id' (0:ℝ)).const_add x).const_mul (freq n))).sin
  simp only [add_zero,mul_one] at hh
  exact hh

lemma cosine_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => cosine_slope n (x+t)) (-(freq n)^2 * tone n x) 0 := by
  have hh := ((((hasDerivAt_id' (0:ℝ)).const_add x).const_mul (freq n)).cos).mul_const (freq n)
  simp only [add_zero,mul_one] at hh
  unfold cosine_slope tone
  convert hh using 1
  ring

lemma along {f : Point → ℝ} (hf : ContDiff ℝ ∞ f) (z : Point) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => f (z+t • axes k)) (D (axes k) f z) 0 :=
  (hf.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt _

lemma first_x (p : ℕ × ℕ) :
    D (axes 0) (field p) = fun z => 2*cosine_slope p.1 z.1*tone p.2 z.2 := by
  funext z
  have hh := along (smooth p) z 0
  simp only [field,show axes 0 = (1,0) from rfl,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_one,mul_zero,add_zero] at hh
  exact hh.unique (((tone_deriv p.1 z.1).const_mul 2).mul_const _)

lemma first_y (p : ℕ × ℕ) :
    D (axes 1) (field p) = fun z => 2*tone p.1 z.1*cosine_slope p.2 z.2 := by
  funext z
  have hh := along (smooth p) z 1
  simp only [field,show axes 1 = (0,1) from rfl,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_one,mul_zero,add_zero] at hh
  exact hh.unique ((tone_deriv p.2 z.2).const_mul _)

lemma d_smooth {f : Point → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 2) :
    ContDiff ℝ ∞ (D (axes k) f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

def omega (p : ℕ × ℕ) (k : Fin 2) := if k = 0 then freq p.1 else freq p.2

lemma second (p : ℕ × ℕ) (z : Point) (k : Fin 2) :
    D (axes k) (D (axes k) (field p)) z = -(omega p k)^2 * field p z := by
  have hh := along (d_smooth (smooth p) k) z k
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · rw [first_x] at hh ⊢
    simp only [show axes 0 = (1,0) from rfl,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,mul_one,mul_zero,add_zero] at hh
    have he := hh.unique (((cosine_deriv p.1 z.1).const_mul 2).mul_const _)
    refine he.trans ?_
    simp [omega,field]
    ring
  · rw [first_y] at hh ⊢
    simp only [show axes 1 = (0,1) from rfl,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,mul_one,mul_zero,add_zero] at hh
    have he := hh.unique ((cosine_deriv p.2 z.2).const_mul _)
    refine he.trans ?_
    simp [omega,field]
    ring

lemma cost_eq (p : ℕ × ℕ) : omega p 0 ^ 2 + omega p 1 ^ 2 = price p := by
  simp [omega,freq,price]
  ring

end FlatContainers.Plane.Dirichlet.Box
#print axioms FlatContainers.Plane.Dirichlet.Box.second
end
