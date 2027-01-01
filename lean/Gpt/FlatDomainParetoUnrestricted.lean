import Gpt.FlatDomainParetoWindow

/-!
For a fixed prefix, the same fractional gain can be achieved without
a terminal cap. Disjoint translates bound the least strip mass. At
the first scalar index we use the cheaper square bound.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Pareto
open Real MeasureTheory Set Filter Sections Slices Cylinder Deck Quota Dirichlet Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

universe u

variable {U : Region} {x E t g V F : ℝ} {n : ℕ} (c : Deck)

lemma regular_strip (ho : c.Opened U) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ c.P) :
    Regular (U ∩ strip a b) := by
  refine ho.base.toRegular.subset ?_ (ho.opens.inter (strip_open _ _))
  rintro z ⟨hz,hz'⟩
  refine ⟨hz,?_⟩
  rw [zero_add]
  exact ⟨ha.trans_lt hz'.1,hz'.2.trans_le hb⟩

lemma strips (ho : c.Opened U) (hx : Light U c.P g x) (hg : 0 < g) (k : ℕ)
    (hk : k*g ≤ c.P) :
    k*land U g x ≤ area (U ∩ strip 0 (k*g)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact measureReal_nonneg
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hk ⊢
    rw [add_mul,one_mul]
    let a := (k:ℝ)*g
    have ha : 0 ≤ a := by unfold a; positivity
    have h₀ : a ≤ c.P := (le_add_of_nonneg_right hg.le).trans hk
    have h₁ := regular_strip c ho le_rfl h₀
    have h₂ := regular_strip c ho ha hk
    have h₃ := regular_strip c ho le_rfl hk
    have hd : Disjoint (U ∩ strip 0 a) (U ∩ strip a (a+g)) :=
      disjoint_left.mpr fun _ hl hr => hl.2.2.not_ge hr.2.1.le
    refine (add_le_add (ih h₀) (hx.minimal a ha hk)).trans ?_
    change area (U ∩ strip 0 a) + area (U ∩ strip a (a+g)) ≤ _
    rw [← area_add h₁ h₂ hd]
    apply area_mono h₃
    rintro z (h|h)
    · exact ⟨h.1,h.2.1,h.2.2.trans_le (le_add_of_nonneg_right hg.le)⟩
    · exact ⟨h.1,ha.trans_lt h.2.1,h.2.2⟩

lemma fraction (ho : c.Opened U) (hx : Light U c.P g x) (hg : 0 < g) (k : ℕ)
    (hk : k*g ≤ c.P) :
    k*land U g x ≤ area (c.slit U 0) := by
  refine (strips c ho hx hg k hk).trans (area_mono ho.base.toRegular ?_)
  rintro z ⟨hz,hz'⟩
  refine ⟨hz,?_⟩
  rw [zero_add]
  exact ⟨hz'.1,hz'.2.trans_le hk⟩

def limitPrice (n : ℕ) := if n = 1 then 2*π^2 else TwoShapes.high n

lemma cap (hu : Body U) (hn : 1 ≤ n) :
    ∃ V, Body V ∧ area V = area U ∧ area V*Dirichlet.eigen V n ≤ limitPrice n ∧
      ∀ i, 1 ≤ i → i ≤ n → Dirichlet.eigen V i ≤ Dirichlet.eigen U i := by
  unfold limitPrice
  split_ifs with h
  · subst n
    rcases le_or_gt (area U*Dirichlet.eigen U 1) (2*π^2) with hh|hh
    · exact ⟨U,hu,rfl,hh,fun _ _ _ => le_rfl⟩
    obtain ⟨Y,hy,ha,he⟩ := normalize unit_square.toBody hu.pos
    have hb := he 1 le_rfl
    rw [unit_square.unit,one_mul] at hb
    have hl := TwoShapes.square_bound (j := 1) (by decide) (by decide)
    norm_num at hl
    have hh' := hb.trans_le hl
    refine ⟨Y,hy,ha,by rw [ha]; exact hh',?_⟩
    intro i hi hin
    rw [le_antisymm hin hi]
    exact le_of_mul_le_mul_left (hh'.trans hh.le) hu.pos
  exact Deck.cap hu hn

lemma arcs_count (n : ℕ) : arcs (60*n) = 5*n := by
  unfold arcs
  rw [show 60*(n:ℝ)/12 = ((5*n:ℕ):ℝ) by push_cast; ring,Nat.ceil_natCast]

lemma enough (ho : c.Opened U) (hv : area (c.slit U 0) = V)
    (hn : 1 ≤ n) (hp : Budget V (60*n) c.P g) (hx : Light U c.P g x) :
    V*limitPrice n ≤ (V-land U g x/10)*(59.9*n) := by
  have hv' : 0 < V := hv ▸ ho.base.pos
  unfold limitPrice
  split_ifs with h
  · subst n
    push_cast
    linarith only [mul_le_mul_of_nonneg_left pi_sq.le hv'.le,(land_le c ho hx).trans hv.le,hv']
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hg : (↑(10:ℕ):ℝ)*g ≤ c.P := by
    refine le_trans ?_ hp.2.le
    rw [arcs_count]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    apply mul_le_mul_of_nonneg_right _ hp.1.le
    push_cast
    linarith only [hn']
  have hh := (fraction c ho hx hp.1 10 hg).trans hv.le
  push_cast at hh
  have hi : π^2 < 9.87 := by
    linarith only [pow_lt_pow_left₀ pi_lt_d4 pi_pos.le (by decide : (2:ℕ) ≠ 0)]
  have hn₀ : 0 ≤ (n:ℝ) := by positivity
  unfold TwoShapes.high
  linarith only [mul_le_mul_of_nonneg_right hh hn₀,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi.le hv'.le) hn₀,
    mul_nonneg hv'.le hn₀]

lemma limit_le (_hn : 1 ≤ n) : limitPrice n ≤ TwoShapes.high n := by
  unfold limitPrice
  split_ifs with h
  · subst n
    unfold TwoShapes.high
    push_cast
    linarith only [sq_nonneg π]
  exact le_rfl

theorem initial (ho : c.Opened U) (hv : area (c.slit U 0) = V)
    (hn : 1 ≤ n) (hp : Budget V (60*n) c.P g) (hx : Light U c.P g x) :
    ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square (Real.sqrt (V*room (TwoShapes.high n))) ∧
      ∀ (α : Phase) j, 1 ≤ j → j ≤ n →
        V*Dirichlet.eigen Y j ≤ (V-land U g x/10)*(c.phaseTwist α).eigen U j := by
  have hv' : 0 < V := hv ▸ ho.base.pos
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨W,hw,ha,h⟩ := Pareto.phase c ho hv (by linarith only [hn'] : 18 ≤ 60*(n:ℝ))
    (by linarith only [hn'] : 59.9*(n:ℝ) < 60*n) hp hx
  obtain ⟨X,hX,ha',hb,hc⟩ := Pareto.cap hw hn
  obtain ⟨Y,hy,hy',hs,hl⟩ := planar hX hn (hb.trans (limit_le hn))
  have he := ha'.trans ha
  rw [he] at hs hb
  refine ⟨Y,hy,hy'.trans he,hs,?_⟩
  intro α i hi hin
  have hu := mul_le_mul_of_nonneg_left (hl i hi hin) hv'.le
  rcases le_or_gt (V*(c.phaseTwist α).eigen U i) (59.9*n) with hh|hh
  · exact hu.trans ((mul_le_mul_of_nonneg_left (hc i hi hin) hv'.le).trans (h α i hi hh))
  · have hh' := enough c ho hv hn hp hx
    have hh'' := hh'.trans (mul_le_mul_of_nonneg_left hh.le (factor c ho hv hx).le)
    rw [mul_left_comm _ V] at hh''
    exact hu.trans ((mul_le_mul_of_nonneg_left (Dirichlet.ordered hX hin) hv'.le).trans
      (hb.trans (le_of_mul_le_mul_left hh'' hv')))

theorem all_orders (ho : c.Opened U) (hv : area (c.slit U 0) = V)
    (hn : 1 ≤ n) (hp : Budget V (60*n) c.P g) :
    ∃ x Y, Light U c.P g x ∧ Body Y ∧ area Y = V ∧
      Y ⊆ square (Real.sqrt (V*room (TwoShapes.high n))) ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ j, 1 ≤ j → j ≤ r*n →
          V*Dirichlet.Vector.level r Y j ≤ (V-land U g x/10)*(model c R h).level U j := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨x,hx⟩ := light_exists ho.base (within c (by linarith only [hn']) hp)
  obtain ⟨Y,hy,ha,hs,h⟩ := initial c ho hv hn hp hx
  refine ⟨x,Y,hx,hy,ha,hs,?_⟩
  intro X _ _ _ R r h' hr j hj hj'
  have ht : (model c R h').base.Opened U := c.periodic_bundle ho (Classical.choice (frame R h')).α
  obtain ⟨i,hi⟩ := (model c R h').row ht hr hj
  rw [Dirichlet.Vector.repeated hy hr hj]
  have hl := h ((model c R h').α i) (index r j) (Nat.succ_pos _)
    ((Dirichlet.Vector.index_iff hr hj).mpr hj')
  exact hl.trans (mul_le_mul_of_nonneg_left hi (factor c ho hv hx).le)

end FlatContainers.Plane.Roll.Pareto
#print axioms FlatContainers.Plane.Roll.Pareto.fraction
#print axioms FlatContainers.Plane.Roll.Pareto.enough
#print axioms FlatContainers.Plane.Roll.Pareto.initial
#print axioms FlatContainers.Plane.Roll.Pareto.all_orders
