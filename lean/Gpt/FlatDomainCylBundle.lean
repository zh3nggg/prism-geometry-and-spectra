import Gpt.FlatDomainCylRows

/-!
The competitor is uniform over all ranks and all finite lists of
phases. The energy window can also be imposed on any one vector level.
-/
noncomputable section
namespace FlatContainers.Plane.Roll
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

namespace Deck
variable (c : Deck) {U : Region} {n : ℕ} {E : ℝ}

def bundle {d : ℕ} (a : Fin d → Phase) : Twist d := ⟨c.P,c.pos,a⟩

lemma periodic_bundle (ho : c.Opened U) {d : ℕ} (a : Fin d → Phase) :
    (c.bundle a).base.Opened U := ⟨ho.opens,ho.per,ho.base⟩

theorem bundle_window (ho : c.Opened U) (hE : 12 < E)
    (hp : 247*area (c.slit U 0)*E/396 ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (c.slit U 0)*E/396)) ∧
      ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j, 1 ≤ j →
      area (c.slit U 0) * (c.bundle a).level U j ≤ E →
      Dirichlet.Vector.level d Y j ≤ (c.bundle a).level U j ∧
        (c.Across U → Dirichlet.Vector.level d Y j < (c.bundle a).level U j) := by
  obtain ⟨Y,hy,ha,hs,h⟩ := c.phase_window ho hE hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro d hd a j hj he
  obtain ⟨i,hi⟩ := (c.bundle a).row (c.periodic_bundle ho a) hd hj
  rw [Dirichlet.Vector.repeated hy hd hj]
  have hl := h (a i) (index d j) (Nat.succ_pos _) ((mul_le_mul_of_nonneg_left hi ho.base.pos.le).trans he)
  exact ⟨hl.1.trans hi,fun hm => (hl.2 hm).trans_le hi⟩

theorem bundle_all (ho : c.Opened U) (hn : 1 ≤ n)
    (hp : 247*area (c.slit U 0)*TwoShapes.high n/396 ≤ c.P^2) :
    ∃ Y, Body Y ∧ area Y = area (c.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (c.slit U 0)*TwoShapes.high n/396)) ∧
      ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j, 1 ≤ j → j ≤ d*n →
      Dirichlet.Vector.level d Y j ≤ (c.bundle a).level U j ∧
        (c.Across U → Dirichlet.Vector.level d Y j < (c.bundle a).level U j) := by
  obtain ⟨Y,hy,ha,hs,h⟩ := c.phase_all ho hn hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro d hd a j hj he
  obtain ⟨i,hi⟩ := (c.bundle a).row (c.periodic_bundle ho a) hd hj
  rw [Dirichlet.Vector.repeated hy hd hj]
  have hl := h (a i) (index d j) (Nat.succ_pos _) ((Dirichlet.Vector.index_iff hd hj).mpr he)
  exact ⟨hl.1.trans hi,fun hm => (hl.2 hm).trans_le hi⟩

end Deck

namespace Twist
variable {U : Region} {j d n : ℕ} {E : ℝ} (T : Twist d)

theorem window (ho : T.base.Opened U) (hd : 1 ≤ d) (_hj : 1 ≤ j) (hE : 12 < E)
    (he : area (T.base.slit U 0) * T.level U j ≤ E)
    (hp : 247*area (T.base.slit U 0)*E/396 ≤ T.P^2) :
    ∃ Y, Body Y ∧ area Y = area (T.base.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (T.base.slit U 0)*E/396)) ∧ ∀ i, 1 ≤ i → i ≤ j →
      Dirichlet.Vector.level d Y i ≤ T.level U i ∧
        (T.base.Across U → Dirichlet.Vector.level d Y i < T.level U i) := by
  obtain ⟨Y,hy,ha,hs,h⟩ := T.base.bundle_window ho hE hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro i hi hij
  have hh : T.level U i ≤ T.level U j := (T.compact ho hd).ordered hij
  exact h d hd T.α i hi ((mul_le_mul_of_nonneg_left hh ho.base.pos.le).trans he)

theorem all_orders (ho : T.base.Opened U) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hp : 247*area (T.base.slit U 0)*TwoShapes.high (index d j)/396 ≤ T.P^2) :
    ∃ Y, Body Y ∧ area Y = area (T.base.slit U 0) ∧
      Y ⊆ square (Real.sqrt (247*area (T.base.slit U 0)*TwoShapes.high (index d j)/396)) ∧
      ∀ i, 1 ≤ i → i ≤ j →
      Dirichlet.Vector.level d Y i ≤ T.level U i ∧
        (T.base.Across U → Dirichlet.Vector.level d Y i < T.level U i) := by
  obtain ⟨Y,hy,ha,hs,h⟩ := T.base.bundle_all ho
    (show 1 ≤ index d j from Nat.succ_pos _) hp
  refine ⟨Y,hy,ha,hs,?_⟩
  intro i hi hij
  exact h d hd T.α i hi (hij.trans ((Dirichlet.Vector.index_iff hd hj).mp le_rfl))

end Twist
end FlatContainers.Plane.Roll
#print axioms FlatContainers.Plane.Roll.Deck.bundle_window
#print axioms FlatContainers.Plane.Roll.Deck.bundle_all
#print axioms FlatContainers.Plane.Roll.Twist.window
#print axioms FlatContainers.Plane.Roll.Twist.all_orders
end


/-!
Comparison with the trivial rank-d bundle in an open square and in
the entire plane, at the exact period threshold.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Twist
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

variable {V L E : ℝ} {j d : ℕ} {I : Set ℝ} {W : Region} (T : Twist d)

def vector (U : Region) (j : ℕ) (i : Fin j) := area (T.base.slit U 0)*T.level U (i.val+1)

def feasible (V : ℝ) (j : ℕ) (I : Set ℝ) : Set (Fin j → ℝ) :=
  {z | ∃ U, T.base.Opened U ∧ area (T.base.slit U 0) = V ∧ V*T.level U j ∈ I ∧
    T.vector U j = z}

def upper (V : ℝ) (j : ℕ) (I : Set ℝ) : Set (Fin j → ℝ) :=
  {z | ∃ y ∈ T.feasible V j I, y ≤ z}

lemma transport (hd : 1 ≤ d) (hj : 1 ≤ j) (hl : L ≤ T.P) (hi : IsLowerSet I)
    (h : ∀ U, T.base.Opened U → area (T.base.slit U 0) = V → V*T.level U j ∈ I →
      ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square L ∧
        ∀ i, 1 ≤ i → i ≤ j → Dirichlet.Vector.level d Y i ≤ T.level U i) :
    T.upper V j I = Dirichlet.Vector.upperSet d (square L) V j I := by
  ext z
  constructor
  · rintro ⟨_,⟨U,hu,hv,he,rfl⟩,hz⟩
    obtain ⟨Y,hy,ha,hs,hle⟩ := h U hu hv he
    have hp : 0 ≤ V := hv ▸ hu.base.pos.le
    refine ⟨Dirichlet.Vector.vector d Y j,⟨Y,hy,ha,hs,hi (mul_le_mul_of_nonneg_left
      (hle j hj le_rfl) hp) he,rfl⟩,?_⟩
    intro i
    apply le_trans _ (hz i)
    unfold Dirichlet.Vector.vector vector
    rw [ha,hv]
    exact mul_le_mul_of_nonneg_left (hle _ (Nat.succ_pos _) i.isLt) hp
  · rintro ⟨_,⟨Y,hy,ha,hs,he,rfl⟩,hz⟩
    obtain ⟨ho,hv,_⟩ := T.base.embed hy hs hl
    have hle (i : ℕ) (hi : 1 ≤ i) :
        T.level (T.base.repeatSet Y) i ≤ Dirichlet.Vector.level d Y i :=
      (T.reverse ho hd hi).trans_eq (congrArg (fun Z => Dirichlet.Vector.level d Z i) hv)
    have hp : 0 ≤ V := ha ▸ hy.pos.le
    refine ⟨T.vector (T.base.repeatSet Y) j,⟨_,ho,by rwa [hv],hi
      (mul_le_mul_of_nonneg_left (hle j hj) hp) he,rfl⟩,?_⟩
    intro i
    apply le_trans _ (hz i)
    unfold Dirichlet.Vector.vector vector
    rw [hv]
    exact mul_le_mul_of_nonneg_left (hle _ (Nat.succ_pos _)) hy.pos.le

theorem upper_window (hd : 1 ≤ d) (hj : 1 ≤ j) (hE : 12 < E) (hp : 247*V*E/396 ≤ T.P^2) :
    T.upper V j (Iic E) = Dirichlet.Vector.upperSet d univ V j (Iic E) ∧
    T.upper V j (Iic E) = Dirichlet.Vector.upperSet d
      (square (Real.sqrt (247*V*E/396))) V j (Iic E) := by
  rw [Dirichlet.Vector.upper_window V E hd hj,and_self]
  refine T.transport hd hj (Real.sqrt_le_iff.mpr ⟨T.pos.le,hp⟩) (IsLowerSet.Iic E) ?_
  rintro U hu rfl he
  obtain ⟨Y,hy,ha,hs,hle⟩ := T.window hu hd hj hE he hp
  exact ⟨Y,hy,ha,hs,fun i hi hij => (hle i hi hij).1⟩

theorem upper_all (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hp : 247*V*TwoShapes.high (index d j)/396 ≤ T.P^2) :
    T.upper V j univ = Dirichlet.Vector.upperSet d univ V j univ ∧
    T.upper V j univ = Dirichlet.Vector.upperSet d
      (square (Real.sqrt (247*V*TwoShapes.high (index d j)/396))) V j univ := by
  rw [TwoShapes.vector_upper V hd hj,and_self]
  refine T.transport hd hj (Real.sqrt_le_iff.mpr ⟨T.pos.le,hp⟩) isLowerSet_univ ?_
  rintro U hu rfl _
  obtain ⟨Y,hy,ha,hs,hle⟩ := T.all_orders hu hd hj hp
  exact ⟨Y,hy,ha,hs,fun i hi hij => (hle i hi hij).1⟩

lemma monotone_result {A B : Set (Fin j → ℝ)}
    (h : ∀ x ∈ A, ∃ y ∈ B, y ≤ x) (h' : ∀ y ∈ B, ∃ x ∈ A, x ≤ y)
    {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) :
    sInf (f '' A) = sInf (f '' B) ∧
    ∀ a, IsLeast (f '' A) a ↔ IsLeast (f '' B) a := by
  have hb : lowerBounds (f '' A) = lowerBounds (f '' B) := by
    ext a
    constructor
    · rintro ha _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,he⟩ := h' _ hy
      exact (ha (mem_image_of_mem f hx)).trans (hf he)
    · rintro ha _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := h _ hx
      exact (ha (mem_image_of_mem f hy)).trans (hf he)
  constructor
  · by_cases ha : A.Nonempty
    · obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy,_⟩ := h x hx
      have he : BddBelow (f '' A) ↔ BddBelow (f '' B) := by
        unfold BddBelow
        rw [hb]
      by_cases hl : BddBelow (f '' A)
      · rw [← csSup_lowerBounds_eq_csInf hl ⟨_,mem_image_of_mem f hx⟩,
          ← csSup_lowerBounds_eq_csInf (he.mp hl) ⟨_,mem_image_of_mem f hy⟩,hb]
      · rw [csInf_of_not_bddBelow hl,csInf_of_not_bddBelow (mt he.mpr hl)]
    · have hB : ¬B.Nonempty := by
        rintro ⟨y,hy⟩
        obtain ⟨x,hx,_⟩ := h' _ hy
        exact ha ⟨x,hx⟩
      rw [not_nonempty_iff_eq_empty.mp ha,not_nonempty_iff_eq_empty.mp hB]
  · intro a
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,ha⟩
      rw [hb] at ha
      obtain ⟨y,hy,he⟩ := h _ hx
      exact ⟨⟨y,hy,le_antisymm (hf he) (ha (mem_image_of_mem f hy))⟩,ha⟩
    · rintro ⟨⟨y,hy,rfl⟩,ha⟩
      rw [← hb] at ha
      obtain ⟨x,hx,he⟩ := h' _ hy
      exact ⟨⟨x,hx,le_antisymm (hf he) (ha (mem_image_of_mem f hx))⟩,ha⟩

theorem objectives (h : T.upper V j I = Dirichlet.Vector.upperSet d W V j I)
    {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) :
    sInf (f '' T.feasible V j I) = sInf (f '' Dirichlet.Vector.feasible d W V j I) ∧
    ∀ a, IsLeast (f '' T.feasible V j I) a ↔
      IsLeast (f '' Dirichlet.Vector.feasible d W V j I) a := by
  refine monotone_result ?_ ?_ hf
  · intro x hx
    change x ∈ Dirichlet.Vector.upperSet d W V j I
    rw [← h]
    exact ⟨x,hx,le_rfl⟩
  · intro y hy
    change y ∈ T.upper V j I
    rw [h]
    exact ⟨y,hy,le_rfl⟩

end FlatContainers.Plane.Roll.Twist
#print axioms FlatContainers.Plane.Roll.Twist.upper_window
#print axioms FlatContainers.Plane.Roll.Twist.upper_all
#print axioms FlatContainers.Plane.Roll.Twist.objectives
