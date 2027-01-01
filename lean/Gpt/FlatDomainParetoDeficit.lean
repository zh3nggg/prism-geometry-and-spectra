import Gpt.FlatDomainParetoProfile

/-!
The uniform relative improvement is defined by a supremum over actual
cylindrical competitors. For infinite test families zero deficit can
be weaker than the absence of a pointwise strict improvement.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Pareto
open Real MeasureTheory Set Filter Sections Slices Cylinder Deck Quota Dirichlet Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

variable {U W : Region} {x E t g V F : ℝ} {n : ℕ} (c : Deck) {J : Set Probe}

def gains (V : ℝ) (U : Region) (J : Set Probe) :=
  {a : ℝ | ∃ W, Aperture.qualifies c V W ∧ ∀ q ∈ J,
    q.level c W ≤ (1-a)*q.level c U}

def deficit (V : ℝ) (U : Region) (J : Set Probe) := sSup (gains c V U J)

def Minimal (V : ℝ) (U : Region) (J : Set Probe) :=
  ¬∃ W, Aperture.qualifies c V W ∧ ∀ q ∈ J, q.level c W < q.level c U

lemma gain_zero (hu : Aperture.qualifies c V U) (J : Set Probe) :
    0 ∈ gains c V U J :=
  ⟨U,hu,fun _ _ => by simp⟩

lemma bound (hu : Aperture.qualifies c V U) (hr : InRange c V g U J) (hj : J.Nonempty) :
    1 ∈ upperBounds (gains c V U J) := by
  obtain ⟨q,hq⟩ := hj
  obtain ⟨x,hx⟩ := light_exists hu.1.base (range_width c hr).2
  obtain ⟨_,_,hi⟩ := improve c hu hr hx
  rintro a ⟨W,hw,h⟩
  have hh := (q.nonnegative c hw.1).trans (h q hq)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (hi q hq).1)

theorem deficit_bound (hu : Aperture.qualifies c V U) (hr : InRange c V g U J)
    (hj : J.Nonempty) : 0 ≤ deficit c V U J ∧ deficit c V U J ≤ 1 := by
  have hb := bound c hu hr hj
  exact ⟨le_csSup ⟨_,hb⟩ (gain_zero c hu J),csSup_le ⟨_,gain_zero c hu J⟩ hb⟩

theorem scarcity (hu : Aperture.qualifies c V U) (hr : InRange c V g U J)
    (hj : J.Nonempty) :
    ∃ x, Light U c.P g x ∧ land U g x ≤ 10*V*deficit c V U J ∧
      (deficit c V U J = 0 → U ∩ strip x (x+g) = ∅) ∧
      (Minimal c V U J → U ∩ strip x (x+g) = ∅) := by
  have hv : 0 < V := hu.2 ▸ hu.1.base.pos
  have hv' : 0 < 10*V := by positivity
  obtain ⟨x,hx⟩ := light_exists hu.1.base (range_width c hr).2
  obtain ⟨W,hw,hi⟩ := improve c hu hr hx
  have ha : land U g x/(10*V) ∈ gains c V U J := ⟨W,hw,fun q hq => (hi q hq).2⟩
  have h : land U g x ≤ 10*V*deficit c V U J := by
    rw [mul_comm,← div_le_iff₀ hv']
    exact le_csSup ⟨_,bound c hu hr hj⟩ ha
  refine ⟨x,hx,h,fun hd => c.empty_strip hu.1 hx ?_,fun hm => c.empty_strip hu.1 hx ?_⟩
  · simpa only [hd,mul_zero] using h
  · by_contra! hpos
    apply hm
    refine ⟨W,hw,?_⟩
    intro q hq
    have hh := hi q hq
    exact hh.2.trans_lt (mul_lt_of_lt_one_left hh.1
      (sub_lt_self _ (div_pos hpos hv')))

lemma grant {F : ℝ} (hv : 0 < V) (hF : 18 ≤ F) (hp : V*fee F ≤ c.P^2) :
    ∃ g, Budget V F c.P g := by
  let r := Real.sqrt V*Real.sqrt (need F)
  have hr : r < c.P := by
    unfold r
    rw [← Real.sqrt_mul hv.le,Real.sqrt_lt (mul_nonneg hv.le (need_nonneg _)) c.pos.le]
    exact (mul_lt_mul_of_pos_left (need_lt hF) hv).trans_le hp
  let g := (c.P-r)/(2*(arcs F:ℝ))
  have ha : 1 ≤ (arcs F:ℝ) := by exact_mod_cast (arc_bounds hF).1
  have h₀ : 0 < (arcs F:ℝ) := zero_lt_one.trans_le ha
  have hg : 0 < g := div_pos (sub_pos.mpr hr) (by positivity)
  have he : (arcs F:ℝ)*g = (c.P-r)/2 := by unfold g; field_simp
  refine ⟨g,hg,?_⟩
  change r + _ < c.P
  rw [he]
  linarith only [hr]

lemma admissible_width (hv : 0 < V) (hn : 1 ≤ n) (hp : 25*V*n ≤ c.P^2) :
    ∃ g, Budget V (60*n) c.P g := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hF : 18 ≤ 60*(n:ℝ) := by linarith only [hn']
  apply grant c hv hF
  unfold fee
  rw [arcs_count]
  push_cast
  linarith only [hp]

theorem stability (hv : 0 < V) (hn : 1 ≤ n) (hp : 25*V*n ≤ c.P^2) :
    ∃ g, 0 < g ∧ ∀ U, Aperture.qualifies c V U →
      ∃ x, Light U c.P g x ∧ ∀ J : Set Probe, J.Nonempty → (∀ q ∈ J, q.j ≤ q.d*n) →
        land U g x ≤ 10*V*deficit c V U J ∧
        (deficit c V U J = 0 → U ∩ strip x (x+g) = ∅) ∧
        (Minimal c V U J → U ∩ strip x (x+g) = ∅) := by
  obtain ⟨g,hg⟩ := admissible_width c hv hn hp
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨g,hg.1,fun U hu => ?_⟩
  obtain ⟨x,hx⟩ := light_exists hu.1.base (within c (by linarith only [hn']) hg)
  refine ⟨x,hx,fun J hj he => ?_⟩
  obtain ⟨y,hy,h,hd,hm⟩ := Pareto.scarcity c hu (Or.inr ⟨n,hn,hg,he⟩) hj
  have hl := hx.minimal y hy.left hy.right
  have he' (hh : U ∩ strip y (y+g) = ∅) : U ∩ strip x (x+g) = ∅ := by
    apply c.empty_strip hu.1 hx
    simpa [land,hh,area] using hl
  exact ⟨hl.trans h,fun hh => he' (hd hh),fun hh => he' (hm hh)⟩

end FlatContainers.Plane.Roll.Pareto
#print axioms FlatContainers.Plane.Roll.Pareto.deficit_bound
#print axioms FlatContainers.Plane.Roll.Pareto.scarcity
#print axioms FlatContainers.Plane.Roll.Pareto.stability
