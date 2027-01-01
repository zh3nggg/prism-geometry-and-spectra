import Gpt.FlatDomainCylEntry

/-!
For monotone optimization at a fixed area, passing between the plane,
a square and the cylinder preserves the coordinatewise upper sets.
The energy filter is imposed before taking each upper set.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Deck
open Real MeasureTheory Set Dirichlet

variable (c : Deck) {V L E : ℝ} {j : ℕ} {I : Set ℝ} {W : Region}

def vector (U : Region) (j : ℕ) (i : Fin j) := area (c.slit U 0)*c.eigen U (i.val+1)

def feasible (V : ℝ) (j : ℕ) (I : Set ℝ) : Set (Fin j → ℝ) :=
  {z | ∃ U, c.Opened U ∧ area (c.slit U 0) = V ∧ V*c.eigen U j ∈ I ∧ c.vector U j = z}

def upper (V : ℝ) (j : ℕ) (I : Set ℝ) : Set (Fin j → ℝ) :=
  {z | ∃ y ∈ c.feasible V j I, y ≤ z}

lemma transport (hj : 1 ≤ j) (hl : L ≤ c.P) (hi : IsLowerSet I)
    (h : ∀ U, c.Opened U → area (c.slit U 0) = V → V*c.eigen U j ∈ I →
      ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square L ∧
        ∀ i, 1 ≤ i → i ≤ j → Dirichlet.eigen Y i ≤ c.eigen U i) :
    c.upper V j I = Order.upper (square L) V j I := by
  ext z
  constructor
  · rintro ⟨_,⟨U,hu,hv,he,rfl⟩,hz⟩
    obtain ⟨Y,hy,ha,hs,hle⟩ := h U hu hv he
    have hp : 0 ≤ V := hv ▸ hu.base.pos.le
    refine ⟨Order.vector Y j,⟨Y,hy,ha,hs,hi (mul_le_mul_of_nonneg_left
      (hle j hj le_rfl) hp) he,rfl⟩,?_⟩
    intro i
    apply le_trans _ (hz i)
    unfold Order.vector vector
    rw [ha,hv]
    exact mul_le_mul_of_nonneg_left (hle _ (Nat.succ_pos _) i.isLt) hp
  · rintro ⟨_,⟨Y,hy,ha,hs,he,rfl⟩,hz⟩
    obtain ⟨ho,hv,hle⟩ := c.embed hy hs hl
    have hp : 0 ≤ V := ha ▸ hy.pos.le
    refine ⟨c.vector (c.repeatSet Y) j,⟨_,ho,by rwa [hv],hi
      (mul_le_mul_of_nonneg_left (hle j) hp) he,rfl⟩,?_⟩
    intro i
    apply le_trans _ (hz i)
    unfold Order.vector vector
    rw [hv]
    exact mul_le_mul_of_nonneg_left (hle _) hy.pos.le

theorem upper_window (hj : 1 ≤ j) (hE : 12 < E) (hp : 247*V*E/396 ≤ c.P^2) :
    c.upper V j (Iic E) = Order.upper univ V j (Iic E) ∧
    c.upper V j (Iic E) = Order.upper (square (Real.sqrt (247*V*E/396))) V j (Iic E) := by
  rw [Endpoint.upper_window V E hj,and_self]
  refine c.transport hj (Real.sqrt_le_iff.mpr ⟨c.pos.le,hp⟩) (IsLowerSet.Iic E) ?_
  rintro U hu rfl he
  obtain ⟨Y,hy,ha,hs,hle⟩ := c.window hu hj hE he hp
  exact ⟨Y,hy,ha,hs,fun i hi hij => (hle i hi hij).1⟩

theorem upper_all (hj : 1 ≤ j) (hp : 247*V*TwoShapes.high j/396 ≤ c.P^2) :
    c.upper V j univ = Order.upper univ V j univ ∧
    c.upper V j univ =
      Order.upper (square (Real.sqrt (247*V*TwoShapes.high j/396))) V j univ := by
  rw [TwoShapes.upper_all V hj,and_self]
  refine c.transport hj (Real.sqrt_le_iff.mpr ⟨c.pos.le,hp⟩) isLowerSet_univ ?_
  rintro U hu rfl _
  obtain ⟨Y,hy,ha,hs,hle⟩ := c.all_orders hu hj hp
  exact ⟨Y,hy,ha,hs,fun i hi hij => (hle i hi hij).1⟩

lemma bound {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) :
    lowerBounds (f '' c.feasible V j I) = lowerBounds (f '' c.upper V j I) := by
  ext a
  constructor
  · rintro ha _ ⟨z,⟨y,hy,hle⟩,rfl⟩
    exact (ha (mem_image_of_mem f hy)).trans (hf hle)
  · rintro ha _ ⟨z,hz,rfl⟩
    exact ha (mem_image_of_mem f (show z ∈ c.upper V j I from ⟨z,hz,le_rfl⟩))

lemma attain {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) {a : ℝ} :
    IsLeast (f '' c.feasible V j I) a ↔ IsLeast (f '' c.upper V j I) a := by
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,ha⟩
    exact ⟨⟨z,⟨z,hz,le_rfl⟩,rfl⟩,by rwa [← c.bound hf]⟩
  · rintro ⟨⟨z,⟨y,hy,hle⟩,rfl⟩,ha⟩
    rw [← c.bound hf] at ha
    exact ⟨⟨y,hy,le_antisymm (hf hle) (ha (mem_image_of_mem f hy))⟩,ha⟩

lemma infimum {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) :
    sInf (f '' c.feasible V j I) = sInf (f '' c.upper V j I) := by
  refine MonotoneOn.csInf_eq_of_subset_of_forall_exists_le ?_ (hf.monotoneOn _)
    (fun z hz => ⟨z,hz,le_rfl⟩) (fun _ hz => hz)
  refine ⟨f 0,?_⟩
  rintro _ ⟨_,⟨_,⟨U,hu,_,_,rfl⟩,hle⟩,rfl⟩
  apply hf
  intro i
  exact (mul_nonneg hu.base.pos.le ((c.compact hu).nonneg (i.val+1))).trans (hle i)

theorem objectives (h : c.upper V j I = Order.upper W V j I)
    {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) :
    sInf (f '' c.feasible V j I) = sInf (f '' Order.feasible W V j I) ∧
    ∀ a, IsLeast (f '' c.feasible V j I) a ↔ IsLeast (f '' Order.feasible W V j I) a := by
  constructor
  · rw [c.infimum hf,h,← Order.infimum hf]
  · intro a
    rw [c.attain hf,h,← Order.attain hf]

end FlatContainers.Plane.Roll.Deck
#print axioms FlatContainers.Plane.Roll.Deck.upper_window
#print axioms FlatContainers.Plane.Roll.Deck.upper_all
#print axioms FlatContainers.Plane.Roll.Deck.objectives
