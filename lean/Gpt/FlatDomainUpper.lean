import Gpt.FlatDomainUnrestricted

/-!
Coordinatewise upper sets and arbitrary order-preserving objectives
for the physical planar spectrum. The admissibility filter on the
last normalized entry is applied on both sides of each identity.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Order
open Real MeasureTheory Set

variable {V E : ℝ} {j : ℕ} {W W' : Region} {I : Set ℝ}

def vector (U : Region) (j : ℕ) (i : Fin j) := area U * eigen U (i.val+1)

def feasible (W : Region) (V : ℝ) (j : ℕ) (I : Set ℝ) : Set (Fin j → ℝ) :=
  {z | ∃ U, Body U ∧ area U = V ∧ U ⊆ W ∧ V*eigen U j ∈ I ∧ vector U j = z}

def upper (W : Region) (V : ℝ) (j : ℕ) (I : Set ℝ) : Set (Fin j → ℝ) :=
  {z | ∃ y ∈ feasible W V j I, y ≤ z}

lemma transport (hj : 1 ≤ j) (hi : IsLowerSet I)
    (h : ∀ U, Body U → area U = V → V*eigen U j ∈ I →
      ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ W ∧
        ∀ i, 1 ≤ i → i ≤ j → eigen Y i ≤ eigen U i) :
    upper univ V j I = upper W V j I := by
  ext z
  constructor
  · rintro ⟨_,⟨U,hu,hv,_,he,rfl⟩,hz⟩
    obtain ⟨Y,hy,ha,hs,hle⟩ := h U hu hv he
    have hp : 0 ≤ V := hv ▸ hu.pos.le
    refine ⟨vector Y j,⟨Y,hy,ha.trans hv,hs,hi (mul_le_mul_of_nonneg_left
      (hle j hj le_rfl) hp) he,rfl⟩,?_⟩
    intro i
    apply le_trans _ (hz i)
    unfold vector
    rw [ha]
    exact mul_le_mul_of_nonneg_left (hle _ (Nat.succ_pos _) i.isLt) hu.pos.le
  · rintro ⟨_,⟨U,hu,hv,_,he,hz⟩,hle⟩
    exact ⟨_,⟨U,hu,hv,subset_univ _,he,hz⟩,hle⟩

theorem window (V E : ℝ) (hj : 1 ≤ j) :
    upper univ V j (Iic E) = upper (square (Real.sqrt (5*V*E/8))) V j (Iic E) := by
  refine transport hj (IsLowerSet.Iic E) ?_
  rintro U hu rfl he
  exact Dirichlet.window hu hj he

theorem unrestricted (V : ℝ) (hj : 1 ≤ j) :
    upper univ V j univ = upper (square (Real.sqrt (375*V*j/8))) V j univ := by
  refine transport hj isLowerSet_univ ?_
  rintro U hu rfl _
  exact Dirichlet.unrestricted hu hj

lemma bound {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) :
    lowerBounds (f '' feasible W V j I) = lowerBounds (f '' upper W V j I) := by
  ext a
  constructor
  · rintro ha _ ⟨z,⟨y,hy,hle⟩,rfl⟩
    exact (ha (mem_image_of_mem f hy)).trans (hf hle)
  · rintro ha _ ⟨z,hz,rfl⟩
    exact ha (mem_image_of_mem f (show z ∈ upper W V j I from ⟨z,hz,le_rfl⟩))

lemma attain {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) {a : ℝ} :
    IsLeast (f '' feasible W V j I) a ↔ IsLeast (f '' upper W V j I) a := by
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,ha⟩
    exact ⟨⟨z,⟨z,hz,le_rfl⟩,rfl⟩,by rwa [← bound hf]⟩
  · rintro ⟨⟨z,⟨y,hy,hle⟩,rfl⟩,ha⟩
    rw [← bound hf] at ha
    exact ⟨⟨y,hy,le_antisymm (hf hle) (ha (mem_image_of_mem f hy))⟩,ha⟩

lemma infimum {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) :
    sInf (f '' feasible W V j I) = sInf (f '' upper W V j I) := by
  refine MonotoneOn.csInf_eq_of_subset_of_forall_exists_le ?_ (hf.monotoneOn _)
    (fun z hz => ⟨z,hz,le_rfl⟩) (fun _ hz => hz)
  refine ⟨f 0,?_⟩
  rintro _ ⟨_,⟨_,⟨U,hu,_,_,_,rfl⟩,hle⟩,rfl⟩
  apply hf
  intro i
  have hp : 0 < eigen U (i.val+1) :=
    (canonical compactness first).positive hu (Nat.succ_pos i.val)
  exact (mul_pos hu.pos hp).le.trans (hle i)

theorem objectives (h : upper W V j I = upper W' V j I)
    {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) :
    sInf (f '' feasible W V j I) = sInf (f '' feasible W' V j I) ∧
    ∀ a, IsLeast (f '' feasible W V j I) a ↔ IsLeast (f '' feasible W' V j I) a := by
  constructor
  · rw [infimum hf,h,← infimum hf]
  · intro a
    rw [attain hf,h,← attain hf]

end FlatContainers.Plane.Dirichlet.Order
#print axioms FlatContainers.Plane.Dirichlet.Order.window
#print axioms FlatContainers.Plane.Dirichlet.Order.unrestricted
#print axioms FlatContainers.Plane.Dirichlet.Order.objectives
