import Gpt.FlatDomainEndHigh
import Gpt.FlatDomainMultiGraph

/-!
Physical vector replacement for all ranks of the trivial complex
bundle in the plane, using the endpoint scalar window and exact
lattice cap. The final bound is imposed on the vector level itself.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Vector
open Real MeasureTheory Set Filter Variational Sob Metric Envelope
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {j d n : ℕ} {a t E : ℝ}
variable {V : ℝ} {I : Set ℝ} {W W' : Region}

theorem exact_window (hu : Body U) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (he : area U*level d U j ≤ E) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (247*area U*E/396)) ∧
      ∀ i, 1 ≤ i → i ≤ j → level d Y i ≤ level d U i := by
  rw [repeated hu hd hj] at he
  obtain ⟨Y,hy,ha,hs,hle⟩ := Endpoint.exact_window hu (show 1 ≤ index d j from Nat.succ_pos _) he
  refine ⟨Y,hy,ha,hs,?_⟩
  intro i hi hij
  rw [repeated hy hd hi,repeated hu hd hi]
  exact hle _ (index_bounds hij).1 (index_bounds hij).2

theorem all_orders (hu : Body U) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    ∃ Y, Body Y ∧ area Y = area U ∧
      Y ⊆ square (Real.sqrt (247*area U*Endpoint.cap (index d j)/396)) ∧
      ∀ i, 1 ≤ i → i ≤ j → level d Y i ≤ level d U i := by
  obtain ⟨Y,hy,ha,hs,hle⟩ := Endpoint.all_orders hu
    (show 1 ≤ index d j from (index_bounds (d := d) hj).1.trans (index_bounds hj).2)
  refine ⟨Y,hy,ha,hs,?_⟩
  intro i hi hij
  rw [repeated hy hd hi,repeated hu hd hi]
  exact hle _ (index_bounds hij).1 (index_bounds hij).2

def vector (d : ℕ) (U : Region) (j : ℕ) (i : Fin j) := area U * level d U (i.val+1)

def feasible (d : ℕ) (W : Region) (V : ℝ) (j : ℕ) (I : Set ℝ) : Set (Fin j → ℝ) :=
  {z | ∃ U, Body U ∧ area U = V ∧ U ⊆ W ∧ V*level d U j ∈ I ∧ vector d U j = z}

def upperSet (d : ℕ) (W : Region) (V : ℝ) (j : ℕ) (I : Set ℝ) : Set (Fin j → ℝ) :=
  {z | ∃ y ∈ feasible d W V j I, y ≤ z}

def duplicate (d j : ℕ) (x : Fin (index d j) → ℝ) (i : Fin j) : ℝ :=
  x ⟨i.val/d,by
    have hh := (index_bounds (d := d) (j := i.val+1) (k := j) i.isLt).2
    simpa [index,Nat.lt_succ_iff] using hh⟩

lemma monotone (d j : ℕ) : Monotone (duplicate d j) :=
  fun _ _ h _ => h _

lemma matrix (hu : Body U) (hd : 1 ≤ d) (j : ℕ) :
    vector d U j = duplicate d j (Order.vector U (index d j)) := by
  funext i
  simp [vector,duplicate,repeated hu hd (Nat.succ_pos _),Order.vector,index]

theorem image (hd : 1 ≤ d) (hj : 1 ≤ j) :
    feasible d W V j I = duplicate d j '' Order.feasible W V (index d j) I := by
  ext z
  constructor
  · rintro ⟨U,hu,hv,hs,he,rfl⟩
    rw [repeated hu hd hj] at he
    exact ⟨_,⟨U,hu,hv,hs,he,rfl⟩,(matrix hu hd j).symm⟩
  · rintro ⟨_,⟨U,hu,hv,hs,he,rfl⟩,rfl⟩
    exact ⟨U,hu,hv,hs,by rwa [repeated hu hd hj],matrix hu hd j⟩

lemma bridge (hd : 1 ≤ d) (hj : 1 ≤ j) :
    upperSet d W V j I = {z | ∃ y ∈ Order.upper W V (index d j) I, duplicate d j y ≤ z} := by
  ext z
  change (∃ y ∈ feasible d W V j I, y ≤ z) ↔ _
  rw [image hd hj]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,hle⟩
    exact ⟨y,⟨y,hy,le_rfl⟩,hle⟩
  · rintro ⟨_,⟨y,hy,hz⟩,hle⟩
    exact ⟨_,mem_image_of_mem _ hy,((monotone d j) hz).trans hle⟩

theorem upper_window (V E : ℝ) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    upperSet d univ V j (Iic E) =
      upperSet d (square (Real.sqrt (247*V*E/396))) V j (Iic E) := by
  rw [bridge hd hj,bridge hd hj,Endpoint.upper_window V E (show 1 ≤ index d j from Nat.succ_pos _)]

theorem upper_all (V : ℝ) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    upperSet d univ V j univ =
      upperSet d (square (Real.sqrt (247*V*Endpoint.cap (index d j)/396))) V j univ := by
  rw [bridge hd hj,bridge hd hj,Endpoint.upper_all V (show 1 ≤ index d j from Nat.succ_pos _)]

theorem objectives (hd : 1 ≤ d) (hj : 1 ≤ j)
    (h : Order.upper W V (index d j) I = Order.upper W' V (index d j) I)
    {f : (Fin j → ℝ) → ℝ} (hf : Monotone f) :
    sInf (f '' feasible d W V j I) = sInf (f '' feasible d W' V j I) ∧
    ∀ a, IsLeast (f '' feasible d W V j I) a ↔ IsLeast (f '' feasible d W' V j I) a := by
  simp only [image hd hj,Set.image_image]
  exact Order.objectives h (hf.comp (monotone d j))

end FlatContainers.Plane.Dirichlet.Vector
#print axioms FlatContainers.Plane.Dirichlet.Vector.exact_window
#print axioms FlatContainers.Plane.Dirichlet.Vector.all_orders
#print axioms FlatContainers.Plane.Dirichlet.Vector.upper_window
#print axioms FlatContainers.Plane.Dirichlet.Vector.upper_all
#print axioms FlatContainers.Plane.Dirichlet.Vector.objectives
