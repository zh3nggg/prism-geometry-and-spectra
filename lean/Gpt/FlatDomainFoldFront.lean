import Gpt.FlatDomainFoldRows

/-!
Comparison of strict lower cones for arbitrary families of tests.
A point of the front records the entire spectral function, including
indices and holonomies absent from the objective.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Front

open Real MeasureTheory Set Sections Slices Dirichlet Envelope Pareto
open scoped ENNReal NNReal Topology Pointwise

abbrev Profile := Probe → ℝ

def plane (Y : Region) : Profile := fun q => eigen Y q.order

def cylinder (c : Deck) (U : Region) : Profile := fun q => q.level c U

def competitors (V : ℝ) (B : Region) : Set Region :=
  {Y | Body Y ∧ area Y = V ∧ Y ⊆ B}

def tested (V E : ℝ) (J : Set Probe) (v : Profile) : Prop :=
  (18 ≤ E ∧ ∀ q ∈ J, V*v q ≤ E) ∨
  (∃ n : ℕ, 1 ≤ n ∧ E = TwoShapes.high n ∧ ∀ q ∈ J, q.j ≤ q.d*n)

def below (S : Set Region) (M : Region → Profile) (J : Set Probe) (v : Profile) : Prop :=
  ∃ W ∈ S, ∀ q ∈ J, M W q < v q

def front (S : Set Region) (M : Region → Profile) (V E : ℝ) (J : Set Probe) : Set Profile :=
  {v | tested V E J v ∧ ¬below S M J v ∧ ∃ U ∈ S, M U = v}

def flat (V E : ℝ) (J : Set Probe) (B : Region) :=
  front (competitors V B) plane V E J

def rolled (c : Deck) (V E : ℝ) (J : Set Probe) :=
  front {U | Aperture.qualifies c V U} (cylinder c) V E J

def box (V E : ℝ) := square (Real.sqrt (V*Quota.room E))

variable {U W Y B : Region} {b V E : ℝ} {n : ℕ} (c : Deck) {J : Set Probe} {v w : Profile}

lemma down (hv : 0 < V) (ht : tested V E J v) (hw : ∀ q ∈ J, w q ≤ v q) :
    tested V E J w := by
  rcases ht with ⟨he,h⟩|h
  · exact Or.inl ⟨he,fun q hq => (mul_le_mul_of_nonneg_left (hw q hq) hv.le).trans (h q hq)⟩
  · exact Or.inr h

lemma fits (hv : 0 < V) (hp : V*Quota.need E ≤ c.P^2) :
    box V E ⊆ square c.P :=
  Endpoint.expand (Real.sqrt_le_iff.mpr ⟨c.pos.le,
    (mul_le_mul_of_nonneg_left (Quota.need_floor E) hv.le).trans hp⟩)

theorem slit (hu : Aperture.qualifies c V U) (hb : b ∈ Icc 0 c.P) (hz : ∀ y, (b,y) ∉ U) :
    c.slit U b ∈ competitors V univ ∧ plane (c.slit U b) = cylinder c U := by
  refine ⟨⟨c.valid hu.1 hb,(c.area_slit hu.1.opens.measurableSet hu.1.per hb).trans hu.2,
    subset_univ _⟩,?_⟩
  funext q
  exact ((c.bundle q.α).exact_seam (c.periodic_bundle hu.1 q.α) hb hz q.hd q.hj).symm

lemma missing (hy : Y ⊆ square c.P) : ∀ y, (0,y) ∉ c.repeatSet Y := by
  intro y h
  obtain ⟨k,z,hz,hk⟩ := mem_iUnion.mp h
  have he : (k:ℝ)*c.P + z.1 = 0 := congrArg Prod.fst hk
  rcases le_or_gt 0 k with hh|hh
  · have hh' : 0 ≤ (k:ℝ) := by exact_mod_cast hh
    exact (add_pos_of_nonneg_of_pos (mul_nonneg hh' c.pos.le) (hy hz).1.1).ne' he
  · have hh' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_right hh' c.pos.le,he,(hy hz).1.2]

theorem embed (hv : 0 < V) (hp : V*Quota.need E ≤ c.P^2)
    (hy : Y ∈ competitors V (box V E)) :
    Aperture.qualifies c V (c.repeatSet Y) ∧ cylinder c (c.repeatSet Y) = plane Y := by
  have hs := hy.2.2.trans (fits c hv hp)
  obtain ⟨ho,he,_⟩ := c.embed hy.1 hs le_rfl
  have hu : Aperture.qualifies c V (c.repeatSet Y) := ⟨ho,(congrArg area he).trans hy.2.1⟩
  have hh := (slit c hu ⟨le_rfl,c.pos.le⟩ (missing c hs)).2
  rw [he] at hh
  exact ⟨hu,hh.symm⟩

lemma terminal (hj : J.Nonempty) (hy : Y ∈ competitors V univ)
    (ht : tested V E J (plane Y)) :
    ∃ n : ℕ, 1 ≤ n ∧ (∀ q ∈ J, 1 ≤ q.order ∧ q.order ≤ n) ∧
      (area Y*eigen Y n ≤ E ∨ E = TwoShapes.high n) := by
  rcases ht with ⟨_,h⟩|⟨n,hn,he,h⟩
  · let D := Dirichlet.finite_below Dirichlet.compactness
    let n := D.count Y (E/area Y)
    have hc (q : Probe) (hq : q ∈ J) : 1 ≤ q.order ∧ q.order ≤ n := by
      have hh : 1 ≤ q.order := Nat.succ_pos _
      refine ⟨hh,(D.counts hy.1 hh).mpr ?_⟩
      rw [le_div_iff₀ hy.1.pos,mul_comm,hy.2.1]
      exact h q hq
    obtain ⟨q,hq⟩ := hj
    have hn := (hc q hq).1.trans (hc q hq).2
    refine ⟨n,hn,hc,Or.inl ?_⟩
    rw [mul_comm,← le_div_iff₀ hy.1.pos]
    exact (D.counts hy.1 hn).mp le_rfl
  · exact ⟨n,hn,fun q hq => ⟨Nat.succ_pos _,(Dirichlet.Vector.index_iff q.hd q.hj).mpr
      (h q hq)⟩,Or.inr he⟩

lemma pack (hj : J.Nonempty) (hy : Y ∈ competitors V univ) (ht : tested V E J (plane Y)) :
    ∃ W ∈ competitors V (box V E), ∀ q ∈ J, plane W q ≤ plane Y q := by
  obtain ⟨n,hn,hq,he⟩ := terminal hj hy ht
  have hh : ∃ W, Body W ∧ area W = area Y ∧ W ⊆ box (area Y) E ∧
      ∀ i, 1 ≤ i → i ≤ n → eigen W i ≤ eigen Y i := by
    rcases he with he|rfl
    · exact Quota.planar hy.1 hn he
    · exact Quota.planar_all hy.1 hn
  obtain ⟨W,hw,ha,hs,h⟩ := hh
  rw [hy.2.1] at hs ha
  exact ⟨W,⟨hw,ha,hs⟩,fun q hj' => h _ (hq q hj').1 (hq q hj').2⟩

lemma from_cylinder (hu : Aperture.qualifies c V U) (hp : V*Quota.need E ≤ c.P^2)
    (ht : tested V E J (cylinder c U)) :
    ∃ Y ∈ competitors V (box V E), ∀ q ∈ J,
      plane Y q ≤ cylinder c U q ∧ (c.Across U → plane Y q < cylinder c U q) := by
  have hp' : area (c.slit U 0)*Quota.need E ≤ c.P^2 := by rwa [hu.2]
  rcases ht with ⟨he,h⟩|⟨n,hn,rfl,h⟩
  · obtain ⟨Y,hy,ha,hs,hb⟩ := Quota.bundle_window c hu.1 he hp'
    rw [hu.2] at ha hs
    refine ⟨Y,⟨hy,ha,hs⟩,fun q hq => ?_⟩
    have hh := hb q.d q.hd q.α q.j q.hj (by rw [hu.2]; exact h q hq)
    rw [Dirichlet.Vector.repeated hy q.hd q.hj] at hh
    exact hh
  · obtain ⟨Y,hy,ha,hs,hb⟩ := Quota.bundle_all c hu.1 hn hp'
    rw [hu.2] at ha hs
    refine ⟨Y,⟨hy,ha,hs⟩,fun q hq => ?_⟩
    have hh := hb q.d q.hd q.α q.j q.hj (h q hq)
    rw [Dirichlet.Vector.repeated hy q.hd q.hj] at hh
    exact hh

theorem lower_square (hv : 0 < V) (hj : J.Nonempty) (ht : tested V E J v) :
    below (competitors V univ) plane J v ↔ below (competitors V (box V E)) plane J v := by
  constructor
  · rintro ⟨Y,hy,h⟩
    obtain ⟨W,hw,hh⟩ := pack hj hy (down hv ht (fun q hq => (h q hq).le))
    exact ⟨W,hw,fun q hq => (hh q hq).trans_lt (h q hq)⟩
  · rintro ⟨Y,hy,h⟩
    exact ⟨Y,⟨hy.1,hy.2.1,subset_univ _⟩,h⟩

theorem lower_cylinder (hv : 0 < V) (hp : V*Quota.need E ≤ c.P^2) (ht : tested V E J v) :
    below {U | Aperture.qualifies c V U} (cylinder c) J v ↔
      below (competitors V (box V E)) plane J v := by
  constructor
  · rintro ⟨U,hu,h⟩
    obtain ⟨Y,hy,hh⟩ := from_cylinder c hu hp (down hv ht (fun q hq => (h q hq).le))
    exact ⟨Y,hy,fun q hq => (hh q hq).1.trans_lt (h q hq)⟩
  · rintro ⟨Y,hy,h⟩
    obtain ⟨hu,he⟩ := embed c hv hp hy
    exact ⟨_,hu,by rw [he]; exact h⟩

lemma repack (hj : J.Nonempty) (hy : Y ∈ competitors V univ)
    (ht : tested V E J (plane Y)) (hm : ¬below (competitors V univ) plane J (plane Y)) :
    (∃ n : ℕ, 1 ≤ n ∧ (∀ q ∈ J, q.order ≤ n) ∧ Endpoint.Minimal Y n ∧ Slim.Limit Y n E) ∧
    ∃ W ∈ competitors V (box V E), plane W = plane Y := by
  obtain ⟨n,hn,hq,he⟩ := terminal hj hy ht
  have hm' : Endpoint.Minimal Y n := by
    intro W hw ha h
    apply hm
    exact ⟨W,⟨hw,ha.trans hy.2.1,subset_univ _⟩,fun q hj' =>
      h _ (hq q hj').1 (hq q hj').2⟩
  have he' : area Y*eigen Y n ≤ E := by
    rcases he with he|rfl
    · exact he
    · by_contra! h
      obtain ⟨X,hx,ha,_,hh⟩ := TwoShapes.cheaper hy.1 hn h
      exact hm' X hx ha hh
  obtain ⟨W,hw,ha,hs,h⟩ := Slim.repack hy.1 hn hm' he'
  rw [hy.2.1] at ha hs
  exact ⟨⟨n,hn,fun q hj' => (hq q hj').2,hm',Slim.size_window hy.1 hn hm' he'⟩,
    W,⟨hw,ha,hs⟩,funext fun q => h q.order (Nat.succ_pos _)⟩

theorem opened (hv : 0 < V) (hp : V*Quota.need E ≤ c.P^2)
    (hu : Aperture.qualifies c V U) (ht : tested V E J (cylinder c U))
    (hm : Pareto.Minimal c V U J) :
    ∃ b ∈ Icc 0 c.P, ∀ y, (b,y) ∉ U := by
  by_contra! h
  have ha : c.Across U := h
  obtain ⟨Y,hy,hh⟩ := from_cylinder c hu hp ht
  obtain ⟨hw,he⟩ := embed c hv hp hy
  exact hm ⟨_,hw,fun q hq => by
    change cylinder c (c.repeatSet Y) q < _
    rw [he]
    exact (hh q hq).2 ha⟩

end FlatContainers.Plane.Roll.Front
#print axioms FlatContainers.Plane.Roll.Front.slit
#print axioms FlatContainers.Plane.Roll.Front.embed
#print axioms FlatContainers.Plane.Roll.Front.lower_square
#print axioms FlatContainers.Plane.Roll.Front.lower_cylinder
#print axioms FlatContainers.Plane.Roll.Front.repack
#print axioms FlatContainers.Plane.Roll.Front.opened
