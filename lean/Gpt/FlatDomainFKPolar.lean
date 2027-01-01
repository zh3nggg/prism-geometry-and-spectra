import Gpt.FlatDomainFKMirror

/-!
The larger value goes to the nearer side of the bisector. The reflected
values form the same unordered pair, and a common Lipschitz bound is
preserved. The order of the poles is chosen with a nearer the origin.
-/
noncomputable section
namespace FlatContainers.Disk
open MeasureTheory Set Filter Metric EuclideanGeometry
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

variable {a b x y : ℂ} {f g : ℂ → ℝ} {L : ℝ≥0}

def polar (a b : ℂ) (f : ℂ → ℝ) (x : ℂ) :=
  if dist x a ≤ dist x b then max (f x) (f (mirror a b x)) else min (f x) (f (mirror a b x))

lemma polar_near (f : ℂ → ℝ) (hx : dist x a ≤ dist x b) :
    polar a b f x = max (f x) (f (mirror a b x)) := ite_eq_left hx

lemma polar_far (f : ℂ → ℝ) (hx : dist x b ≤ dist x a) :
    polar a b f x = min (f x) (f (mirror a b x)) := by
  rcases hx.eq_or_lt with h|h
  · rw [polar_near f h.ge,mirror_fix h.symm,max_self,min_self]
  exact ite_eq_right h.not_ge

lemma polar_pair (a b x : ℂ) (f : ℂ → ℝ) (F : ℝ → ℝ) :
    F (polar a b f x) + F (polar a b f (mirror a b x)) =
      F (f x) + F (f (mirror a b x)) := by
  rcases le_total (dist x a) (dist x b) with h|h
  · rw [polar_near f h,polar_far f (x := mirror a b x) (by simpa using h),mirror_mirror]
    rcases le_total (f x) (f (mirror a b x)) with h|h
    · rw [max_eq_right h,min_eq_right h,add_comm]
    · rw [max_eq_left h,min_eq_left h]
  · rw [polar_far f h,polar_near f (x := mirror a b x) (by simpa using h),mirror_mirror]
    rcases le_total (f x) (f (mirror a b x)) with h|h
    · rw [min_eq_left h,max_eq_left h]
    · rw [min_eq_right h,max_eq_right h,add_comm]

lemma lip_mirror (a b : ℂ) (hf : LipschitzWith L f) : LipschitzWith L (f ∘ mirror a b) := by
  simpa only [mul_one] using hf.comp (mirror a b).isometry.lipschitzWith

lemma near_bound (hf : LipschitzWith L f) (hx : dist x a ≤ dist x b)
    (hy : dist y a ≤ dist y b) :
    dist (polar a b f x) (polar a b f y) ≤ (L : ℝ) * dist x y := by
  rw [polar_near f hx,polar_near f hy]
  have h := hf.max (lip_mirror a b hf)
  rw [max_self] at h
  exact h.dist_le_mul _ _

lemma far_bound (hf : LipschitzWith L f) (hx : dist x b ≤ dist x a)
    (hy : dist y b ≤ dist y a) :
    dist (polar a b f x) (polar a b f y) ≤ (L : ℝ) * dist x y := by
  rw [polar_far f hx,polar_far f hy]
  have h := hf.min (lip_mirror a b hf)
  rw [max_self] at h
  exact h.dist_le_mul _ _

lemma cross_bound (hf : LipschitzWith L f) (hx : dist x a ≤ dist x b)
    (hy : dist y b ≤ dist y a) :
    dist (polar a b f x) (polar a b f y) ≤ (L : ℝ) * dist x y := by
  obtain ⟨z,hz,he⟩ := crossing hx hy
  exact (dist_triangle _ (polar a b f z) _).trans
    ((add_le_add (near_bound hf hx hz.le) (far_bound hf hz.ge hy)).trans_eq
      (by rw [← mul_add,he]))

theorem polar_lip (a b : ℂ) (hf : LipschitzWith L f) : LipschitzWith L (polar a b f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases le_total (dist x a) (dist x b) with hx|hx <;>
    rcases le_total (dist y a) (dist y b) with hy|hy
  · exact near_bound hf hx hy
  · exact cross_bound hf hx hy
  · rw [dist_comm,dist_comm x y]
    exact cross_bound hf hy hx
  · exact far_bound hf hx hy

lemma polar_positive (hf : ∀ x, 0 ≤ f x) (a b x : ℂ) : 0 ≤ polar a b f x := by
  unfold polar
  split
  · exact (hf x).trans (le_max_left _ _)
  · exact le_min (hf _) (hf _)

lemma polar_zero {R : ℝ} (hab : ‖a‖ ≤ ‖b‖) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x, R < ‖x‖ → f x = 0) : ∀ x, R < ‖x‖ → polar a b f x = 0 := by
  intro x hx
  rcases le_total (dist x a) (dist x b) with h|h
  · rw [polar_near f h,hs x hx,hs _ (hx.trans_le (near hab h)),max_self]
  · rw [polar_far f h,hs x hx,min_eq_left (hf _)]

end FlatContainers.Disk
#print axioms FlatContainers.Disk.polar_lip
