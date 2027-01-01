import Gpt.FlatDomainTurnSize

/-!
Expose the pairwise Euclidean chord bound, independently of any
convention for suprema of unbounded sets of real numbers.
An open component fits in an open square of the *same* width.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Endpoint
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {U X Y : Region} {j : ℕ} {a : Bool} {E L : ℝ}

abbrev S := canonical compactness first

theorem data : S.Inputs H K :=
  inputs first (fun _ _ => rfl) (lists _ _ first) charts.folds

def Minimal (U : Region) (n : ℕ) :=
  ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ n → eigen V i < eigen U i

theorem component_chord (hu : Body U) (hj : 1 ≤ j) (hm : Minimal U j)
    (hx : X ∈ components U) {z w : Point} (hz : z ∈ X) (hw : w ∈ X) :
    chord z w ≤ area X*Real.sqrt (247*eigen U j/396) := by
  have h : S.Minimal j U := hm
  obtain ⟨hd,he⟩ := Component.split (Component.subset hx)
  exact h.chord_bound data isotropic hu hj (Component.body hu.toRegular hx)
    (Component.rest hu.toRegular hx) hd he (Component.connected hx) hz hw

lemma dist_le (z w : Point) : dist z w ≤ chord z w := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)))
    (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)))

theorem bounded (hu : Body U) (hj : 1 ≤ j) (hm : Minimal U j) : Bornology.IsBounded U := by
  have hf : (components U).Finite :=
    Spectrum.Minimal.components_finite (S := S) hm hu hj
  have hs : U ⊆ ⋃₀ components U :=
    fun z hz => ⟨_,⟨z,hz,rfl⟩,mem_connectedComponentIn hz⟩
  apply Bornology.IsBounded.subset _ hs
  rw [Bornology.isBounded_sUnion hf]
  intro X hx
  exact Metric.isBounded_iff.mpr ⟨_,fun z hz w hw =>
    (dist_le z w).trans (component_chord hu hj hm hx hz hw)⟩

lemma interval {A : Set ℝ} (ha : IsOpen A) (hn : A.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ A, x-y ≤ L) (x : ℝ) (hx : x ∈ A) :
    sInf A < x ∧ x < sInf A + L := by
  have hl (z : ℝ) (hz : z ∈ A) : z-L ≤ sInf A :=
    le_csInf hn (fun w hw => by linarith only [h z hz w hw])
  obtain ⟨a,b,⟨ha',hb'⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ha.mem_nhds hx)
  obtain ⟨y,h1,h2⟩ := exists_between ha'
  obtain ⟨z,h3,h4⟩ := exists_between hb'
  have hb : BddBelow A := ⟨x-L,fun w hw => by linarith only [h x hx w hw]⟩
  exact ⟨(csInf_le hb (hs ⟨h1,h2.trans hb'⟩)).trans_lt h2,
    by linarith only [h3,hl z (hs ⟨ha'.trans h3,h4⟩)]⟩

lemma strip (hx : Body X) (a : Bool)
    (h : ∀ z ∈ X, ∀ w ∈ X, chord z w ≤ L) : Thin X a L := by
  have hm : IsOpenMap (coord a) := by
    cases a
    · exact isOpenMap_fst
    · exact isOpenMap_snd
  have hd : ∀ x ∈ coord a '' X, ∀ y ∈ coord a '' X, x-y ≤ L := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    refine le_trans ?_ ((dist_le z w).trans (h z hz w hw))
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    cases a
    · exact (le_abs_self _).trans (le_max_left _ _)
    · exact (le_abs_self _).trans (le_max_right _ _)
  exact ⟨_,fun z hz => interval (hm X hx.opens) (hx.inhabited.image _) hd _ (mem_image_of_mem _ hz)⟩

lemma individual (hu : Body U) (hj : 1 ≤ j) (hm : Minimal U j)
    (hx : X ∈ components U) :
    ∃ v : Point, v +ᵥ X ⊆ square (area X*Real.sqrt (247*eigen U j/396)) := by
  have hf := Component.body hu.toRegular hx
  exact fit (strip hf false (fun _ hz _ hw => component_chord hu hj hm hx hz hw))
    (strip hf true (fun _ hz _ hw => component_chord hu hj hm hx hz hw))

end FlatContainers.Plane.Dirichlet.Endpoint
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.component_chord
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.bounded
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.individual
end


/-!
Pack every component by translation alone. The empty family is
admitted, and the conclusion compares the inclusive counting
function at every real threshold.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Endpoint
open Real MeasureTheory Set Filter Variational Sob Metric
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {U X Y : Region} {j : ℕ} {a : Bool} {E L : ℝ}

lemma shift (hx : Regular X) (v : Point) (t : ℝ) :
    S.count (v +ᵥ X) t = S.count X t := by
  have hh (Y : Region) (hy : Regular Y) (w : Point) : S.count Y t ≤ S.count (w +ᵥ Y) t :=
    Spectrum.Covers.translate (S := S) (L := t) (fun _ _ => le_rfl) hy w t le_rfl
  exact le_antisymm (by simpa using hh _ (hx.translate v) (-v)) (hh _ hx v)

lemma add_box {b d : ℝ} (hx : X ⊆ square b) (hy : Y ⊆ square d) (hb : 0 < b) (hd : 0 ≤ d) :
    Disjoint X ((b,(0:ℝ)) +ᵥ Y) ∧ X ∪ ((b,(0:ℝ)) +ᵥ Y) ⊆ square (b+d) := by
  rcases hd.eq_or_lt with he|he
  · have hy' : Y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      exact (lt_irrefl _ (he ▸ (hy hz).1.1.trans (hy hz).1.2))
    simpa [hy',← he] using hx
  · exact stack hx hy hb he

def glued (F : Finset Region) : Region := ⋃ X ∈ F, X

lemma selected (hu : Body U) (hj : 1 ≤ j) (hm : Minimal U j) (F : Finset Region)
    (hf : ∀ X ∈ F, X ∈ components U) :
    Regular (glued F) ∧ ∃ Y, Regular Y ∧ area Y = area (glued F) ∧
      Y ⊆ square (area (glued F)*Real.sqrt (247*eigen U j/396)) ∧
      ∀ t, S.count Y t = S.count (glued F) t := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have he : glued ∅ = ∅ := by simp [glued]
    rw [he]
    exact ⟨empty_regular,∅,empty_regular,rfl,empty_subset _,fun _ => rfl⟩
  | @insert X F hn ih =>
    have hx := hf X (Finset.mem_insert_self _ _)
    have hX := Component.body hu.toRegular hx
    have hh (Z : Region) (hz : Z ∈ F) := hf Z (Finset.mem_insert_of_mem hz)
    obtain ⟨hr,Y,hy,ha,hb,hc⟩ := ih hh
    have he : glued (insert X F) = X ∪ glued F := by simp [glued]
    have hd : Disjoint X (glued F) := by
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨Z,hzZ⟩ := mem_iUnion.mp hz'
      obtain ⟨hZ,hzZ'⟩ := mem_iUnion.mp hzZ
      have hne : X ≠ Z := fun he => hn (he.symm ▸ hZ)
      exact disjoint_left.mp (Component.disjoint hx (hh Z hZ) hne) hz hzZ'
    obtain ⟨v,hv⟩ := individual hu hj hm hx
    let L := Real.sqrt (247*eigen U j/396)
    have hp : 0 < eigen U j := S.positive hu hj
    have hL : 0 < L := by unfold L; positivity
    obtain ⟨hd',hs⟩ := add_box hv hb (mul_pos hX.pos hL)
      (mul_nonneg measureReal_nonneg hL.le)
    let w : Point := (area X*L,0)
    have hx' := (hX.translate v).toRegular
    have hy' := hy.translate w
    rw [he]
    refine ⟨hX.toRegular.union hr,_,hx'.union hy',?_,?_,?_⟩
    · rw [area_add hx' hy' hd',area_translate,area_translate,ha,area_add hX.toRegular hr hd]
    · rw [area_add hX.toRegular hr hd,add_mul]
      exact hs
    · intro t
      rw [S.add hx' hy' hd',shift hX.toRegular,shift hy,hc,S.add hX.toRegular hr hd]

theorem repack (hu : Body U) (hj : 1 ≤ j) (hm : Minimal U j) :
    ∃ Y, Body Y ∧ area Y = area U ∧
      Y ⊆ square (area U*Real.sqrt (247*eigen U j/396)) ∧
      ∀ i, 1 ≤ i → eigen Y i = eigen U i := by
  classical
  have h : S.Minimal j U := hm
  let F := (h.components_finite hu hj).toFinset
  have hf : (F : Set Region) = components U := Set.Finite.coe_toFinset _
  have hx (X : Region) (hX : X ∈ F) : X ∈ components U := by rw [← hf]; exact hX
  have he : glued F = U := by
    refine Subset.antisymm (iUnion_subset fun X => iUnion_subset fun hX =>
      Component.subset (hx X hX)) ?_
    intro z hz
    have hh : connectedComponentIn U z ∈ F := by
      change connectedComponentIn U z ∈ (F : Set Region)
      rw [hf]
      exact ⟨z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hh,mem_connectedComponentIn hz⟩⟩
  obtain ⟨_,Y,hy,ha,hs,hc⟩ := selected hu hj hm F hx
  rw [he] at ha hs hc
  have hY := S.body_of_count hy (show 1 ≤ S.count Y (S.value U 1) by
    rw [hc]
    exact (S.counts hu le_rfl).mpr le_rfl)
  refine ⟨Y,hY,ha,hs,?_⟩
  intro i hi
  change S.value Y i = S.value U i
  apply le_antisymm
  · rw [← S.counts hY hi,hc,S.counts hu hi]
  · rw [← S.counts hu hi,← hc,S.counts hY hi]

end FlatContainers.Plane.Dirichlet.Endpoint
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.selected
#print axioms FlatContainers.Plane.Dirichlet.Endpoint.repack
end
