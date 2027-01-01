import Gpt.FlatDomainForm

/-!
A strict Rayleigh inequality on a finite-dimensional unit sphere is
stable under simultaneous perturbation of all graph vectors. No choice
of an orthogonal basis in the form domain is needed.
-/
noncomputable section
namespace FlatContainers.Variational
open Set Metric

variable {j : ℕ} {a b : ℝ} {H K G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

def combine (v : Fin j → G) : Coeff j →ₗ[ℂ] G where
  toFun x := ∑ i, x i • v i
  map_add' x y := by
    change (∑ i, (x i + y i) • v i) = _
    simp only [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ i, (c * x i) • v i) = c • ∑ i, x i • v i
    simp only [mul_smul,Finset.smul_sum]

lemma combine_continuous : Continuous (fun q : (Fin j → G) × Coeff j => combine q.1 q.2) := by
  change Continuous (fun q : (Fin j → G) × Coeff j => ∑ i, q.2 i • q.1 i)
  fun_prop

lemma combine_basis (T : Coeff j →ₗ[ℂ] G) (x : Coeff j) :
    combine (fun i => T (EuclideanSpace.basisFun (Fin j) ℂ i)) x = T x := by
  change (∑ i, x i • T (EuclideanSpace.basisFun (Fin j) ℂ i)) = T x
  have hh := congrArg T ((EuclideanSpace.basisFun (Fin j) ℂ).sum_repr x)
  simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr] using hh

def Strict (b : ℝ) (q : H × K) := 0 < ‖q.1‖^2 ∧ ‖q.2‖^2 < b * ‖q.1‖^2

lemma tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {v : Fin j → X} {B : Set Y} {P : (Fin j → X) → Y → Prop}
    (hv : ∀ i, v i ∈ closure A) (hb : IsCompact B)
    (ho : IsOpen {q : (Fin j → X) × Y | P q.1 q.2})
    (hs : ∀ x ∈ B, P v x) :
    ∃ w : Fin j → X, (∀ i, w i ∈ A) ∧ ∀ x ∈ B, P w x := by
  have ht : {v} ×ˢ B ⊆ {q : (Fin j → X) × Y | P q.1 q.2} := by
    rintro ⟨v',x⟩ ⟨hh,hx⟩
    change v' = v at hh
    subst v'
    exact hs x hx
  obtain ⟨U,V,hu,_,hu',hv',hh⟩ := generalized_tube_lemma isCompact_singleton hb ho ht
  have hd : v ∈ closure (Set.pi univ (fun _ => A)) := mem_closure_pi.mpr (fun i _ => hv i)
  obtain ⟨w,hw,ha⟩ := mem_closure_iff.mp hd U hu (hu' (mem_singleton _))
  exact ⟨w,fun i => ha i (mem_univ i),fun x hx =>
    hh (show (w,x) ∈ U ×ˢ V from ⟨hw,hv' hx⟩)⟩

omit [InnerProductSpace ℂ H] [InnerProductSpace ℂ K] in
lemma strict_open : IsOpen {q : H × K | Strict b q} := by
  have hu : Continuous (fun q : H × K => ‖q.1‖^2) := continuous_fst.norm.pow 2
  have hv : Continuous (fun q : H × K => ‖q.2‖^2) := continuous_snd.norm.pow 2
  have hb : Continuous (fun q : H × K => b*‖q.1‖^2) := continuous_const.mul hu
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) hu).inter (isOpen_lt hv hb)

lemma perturb {A : Set (H × K)} {v : Fin j → H × K}
    (hv : ∀ i, v i ∈ closure A)
    (hs : ∀ x : Coeff j, ‖x‖ = 1 → Strict b (combine v x)) :
    ∃ w : Fin j → H × K, (∀ i, w i ∈ A) ∧
      ∀ x : Coeff j, ‖x‖ = 1 → Strict b (combine w x) := by
  have ht : IsCompact (sphere (0 : Coeff j) 1) := isCompact_sphere _ _
  have h := tube (P := fun w x => Strict b (combine w x)) hv ht
    (by
      change IsOpen ((fun q : (Fin j → H × K) × Coeff j => combine q.1 q.2) ⁻¹'
        {p : H × K | Strict b p})
      exact (strict_open (b := b)).preimage combine_continuous)
    (fun x hx => hs x (by simpa only [mem_sphere,dist_zero_right] using hx))
  simpa only [mem_sphere,dist_zero_right] using h

namespace Form
variable (T : Form H K)

def link : T.domain →ₗ[ℂ] H × K := T.domain.subtype.prod T.gradient

lemma link_comb (v : Fin j → T.domain) (x : Coeff j) :
    combine (fun i => T.link (v i)) x = T.link (combine v x) := by
  change (∑ i, x i • T.link (v i)) = T.link (∑ i, x i • v i)
  rw [map_sum]
  simp only [map_smul]

lemma strict (R : Coeff j →ₗ[ℂ] T.domain) (hr : Function.Injective R)
    (he : ∀ x, ‖T.gradient (R x)‖^2 ≤ a*‖R x‖^2) (hab : a < b)
    (x : Coeff j) (hx : ‖x‖ = 1) : Strict b (T.link (R x)) := by
  have hn : R x ≠ 0 := by
    intro hz
    have hh := hr (hz.trans (map_zero R).symm)
    simp [hh] at hx
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
  exact ⟨hp,(he x).trans_lt (mul_lt_mul_of_pos_right hab hp)⟩

theorem approximate {ι : Type*} (B : ι → Form H K) (A : Set (H × K))
    (hd : ∀ x, T.link x ∈ closure A)
    (hf : ∀ w : Fin j → H × K, (∀ i, w i ∈ A) → ∃ l, ∀ i, w i ∈ (B l).link.range)
    (ha : a ∈ T.admissible j) (hab : a < b) : ∃ l, b ∈ (B l).admissible j := by
  obtain ⟨ha,R,hr,he⟩ := ha
  let Q := T.link.comp R
  let v (i : Fin j) := Q (EuclideanSpace.basisFun _ ℂ i)
  have hs (x : Coeff j) (hx : ‖x‖ = 1) : Strict b (combine v x) := by
    unfold v
    rw [combine_basis Q]
    exact T.strict R hr he hab x hx
  obtain ⟨w,hw,hs'⟩ := perturb (v := v) (fun i => hd _) hs
  obtain ⟨l,hl⟩ := hf w hw
  choose y hy using (fun i => (show ∃ u, (B l).link u = w i from hl i))
  refine ⟨l,((B l).sphere (combine y) (ha.trans hab.le) ?_).2.2.1⟩
  intro x hx
  have hw' : Strict b ((B l).link (combine y x)) := by
    rw [← link_comb,show (fun i => (B l).link (y i)) = w from funext hy]
    exact hs' x hx
  exact ⟨hw'.1,hw'.2.le⟩

end Form
end FlatContainers.Variational
