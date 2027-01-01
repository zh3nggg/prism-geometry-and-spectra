import Gpt.FlatDomainPhaseMeter

/-!
Planar inputs, in volume units. All tests are real, smooth and compactly
supported inside an arbitrary finite-area open plane set. The four
external inequalities are singled out as hypotheses in Euclidean.
The scalar test infimum and the change of units are explicit.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

namespace Scalar

structure Trial (X : Region) where
  f : Point → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ X
  unit : ∀ x, f x ∈ Icc 0 1

variable {X : Region}

def square (f : Point → ℝ) (x : Point) :=
  D (1,0) f x ^ 2 + D (0,1) f x ^ 2

def charge (u : Trial X) (r : ℝ) :=
  ∫ x in X, ((1-u.f x)^2+r*square u.f x)

def loss (X : Region) (r : ℝ) := sInf (Set.range (fun u : Trial X => charge u r))

lemma feasible (X : Region) : Nonempty (Trial X) :=
  ⟨⟨fun _ => 0,contDiff_const,by simp [HasCompactSupport],by simp,fun _ =>
      ⟨le_rfl,zero_le_one⟩⟩⟩

lemma lower {r A : ℝ} (h : ∀ u : Trial X, A ≤ charge u r) :
    A ≤ loss X r := by
  obtain ⟨u⟩ := feasible X
  exact le_csInf ⟨_,u,rfl⟩ (by rintro _ ⟨w,rfl⟩; exact h w)

lemma positive (X : Region) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ loss X r := by
  apply lower
  intro u
  exact integral_nonneg (fun _ => add_nonneg (sq_nonneg _)
    (mul_nonneg hr (add_nonneg (sq_nonneg _) (sq_nonneg _))))

end Scalar

def deficit {X : Region} (h : Body X) {v : ℝ} (hv : 0 < v) (E : ℝ) : ℝ :=
  area X - 8*π*v*(planar h hv).mean E/E^2

/-- External planar estimates in the normalization of Goel,
Hexagon 2612.09833v1, Theorem 3.2, Theorem 8.1 and Lemma 5.1.
The physical spectral threshold is E/v and the count here is closed. -/
structure Euclidean : Prop where
  lower : ∀ {X : Region} (h : Body X) {v : ℝ} (hv : 0 < v) {E : ℝ}, 0 < E →
    Scalar.loss X (v/(3*E)) ≤ deficit h hv E
  upper : ∀ {X : Region} (h : Body X) {v : ℝ} (hv : 0 < v) {E r : ℝ}, 0 < E → 0 < r →
    deficit h hv E ≤ (1+6*(v/(3*E))/r)*Scalar.loss X r
  below : ∀ {X : Region} (h : Body X) {v : ℝ} (hv : 0 < v) {E : ℝ}, 0 < E →
    area X*E/(4*π*v) - (planar h hv).n E ≤ 32*E/(4*π*v)*Scalar.loss X (v/(3*E))
  above : ∀ {X : Region} (h : Body X) {v : ℝ} (hv : 0 < v) {t E : ℝ}, 0 < t → t ≤ E →
    ((planar h hv).n t:ℝ) - area X*t/(4*π*v) ≤ 44*√(t*E)/(4*π*v)*deficit h hv E

def debt (L : Ladder) (q : ℕ) (E : ℝ) := E^2/8 - L.mean E/(q:ℝ)

structure Sheet (L : Ladder) (q : ℕ) : Prop where
  lower : ∀ E : ℝ, 0 < E → E^2/(4*(1+√(1+3*E))) ≤ debt L q E
  scale : ∀ E t : ℝ, 0 < t → t ≤ E → debt L q t ≤ 7*t*(debt L q E/E)
  less : ∀ E : ℝ, 0 < E → E/4-L.n E/(q:ℝ) ≤ 64*(debt L q E/E)
  more : ∀ E t : ℝ, 0 < t → t ≤ E → L.n t/(q:ℝ) ≤ t/4+88*(debt L q E/E)

namespace Euclidean
variable {X : Region} {v E t : ℝ} {q : ℕ}
    (h : Body X) (hv : 0 < v) (hq : 0 < q) (ha : area X = q*π*v)

lemma convert (ha : area X = q*π*v) (hq : 0 < q) (he : 0 < E) :
    deficit h hv E = (8*q*π*v/E^2)*debt (planar h hv) q E := by
  have hp := Real.pi_pos
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  rw [deficit,debt,ha]
  field_simp

include hq ha

theorem sheet (g : Euclidean)
    (hs : ∀ E : ℝ, 0 < E → 2*area X/(1+√(1+3*E)) ≤ Scalar.loss X (v/(3*E))) :
    Sheet (planar h hv) q := by
  have hp := Real.pi_pos
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hl (E : ℝ) (he : 0 < E) :
      0 ≤ deficit h hv E :=
    (Scalar.positive X (by positivity : 0 ≤ v/(3*E))).trans (g.lower h hv he)
  constructor
  · intro E he
    have hh := (hs E he).trans (g.lower h hv he)
    rw [ha,convert h hv ha hq he] at hh
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*q*π*v/E^2)
    exact le_trans (by field_simp; linarith) hh
  · intro E t ht hte
    have he := ht.trans_le hte
    have hr : 1+6*(v/(3*t))/(v/(3*E)) ≤ 7*E/t := by
      field_simp
      linarith
    have hh := (g.upper h hv ht (by positivity : 0 < v/(3*E))).trans
      ((mul_le_mul_of_nonneg_right hr (Scalar.positive X (by positivity))).trans
        (mul_le_mul_of_nonneg_left (g.lower h hv he) (by positivity)))
    rw [convert h hv ha hq ht,convert h hv ha hq he] at hh
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*q*π*v/t^2)
    exact hh.trans_eq (by field_simp)
  · intro E he
    have hh := (g.below h hv he).trans
      (mul_le_mul_of_nonneg_left (g.lower h hv he) (by positivity))
    rw [ha,convert h hv ha hq he] at hh
    apply le_of_mul_le_mul_left _ hq'
    calc
      _ = q*π*v*E/(4*π*v) - (planar h hv).n E := by field_simp
      _ ≤ _ := hh
      _ = _ := by field_simp; ring
  · intro E t ht hte
    have he := ht.trans_le hte
    have hr : √(t*E) ≤ E :=
      Real.sqrt_le_iff.mpr ⟨he.le,by rw [sq]; exact mul_le_mul_of_nonneg_right hte he.le⟩
    have hh := (g.above h hv ht hte).trans
      (mul_le_mul_of_nonneg_right (show 44*√(t*E)/(4*π*v) ≤ 44*E/(4*π*v) by gcongr)
        (hl E he))
    rw [ha,convert h hv ha hq he] at hh
    rw [← sub_le_iff_le_add']
    apply le_of_mul_le_mul_left _ hq'
    calc
      _ = ((planar h hv).n t : ℝ) - q*π*v*t/(4*π*v) := by field_simp
      _ ≤ _ := hh
      _ = _ := by field_simp; ring

end Euclidean
end FlatContainers.Phase
