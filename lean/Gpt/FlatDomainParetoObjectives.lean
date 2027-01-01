import Gpt.FlatDomainParetoDeficit

/-!
Single-level deficits require a shorter period than simultaneous
improvement of a prescribed finite prefix. In this application no
terminal bound is imposed on the input. All strips and constants
work simultaneously for every smaller ceiling index.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Pareto
open Real MeasureTheory Set Filter Sections Slices Cylinder Deck Quota Dirichlet Envelope Holonomy
open scoped ENNReal NNReal Topology Pointwise

variable {U W : Region} {x E t g V F : ℝ} {n : ℕ} (c : Deck) {J : Set Probe}

lemma single_width (hv : 0 < V) (hn : 1 ≤ n) (hp : 10*V*n ≤ c.P^2) :
    ∃ g, Budget V (24*n) c.P g := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply grant c hv (by linarith only [hn'])
  have hh : arcs (24*n) = 2*n := by
    unfold arcs
    rw [show 24*(n:ℝ)/12 = ((2*n:ℕ):ℝ) by push_cast; ring,Nat.ceil_natCast]
  rw [fee,hh]
  push_cast
  linarith only [hp]

lemma high (hu : Aperture.qualifies c V U) (hn : 1 ≤ n) (hx : Light U c.P g x)
    (q : Probe) (hq : q.order ≤ n) (h : 23*n < V*q.level c U) :
    Aperture.best q.order ≤ (V-land U g x/10)*q.level c U := by
  have he := Aperture.ceiling (show 1 ≤ q.order from Nat.succ_pos _)
  have he' : Aperture.best q.order ≤ 20*n := by
    have hh : (q.order:ℝ) ≤ n := by exact_mod_cast hq
    linarith only [he,hh,mul_le_mul_of_nonneg_right pi_sq.le (Nat.cast_nonneg (α := ℝ) q.order)]
  have hm := (land_le c hu.1 hx).trans hu.2.le
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [he',h,hn',mul_le_mul_of_nonneg_right hm (q.nonnegative c hu.1)]

lemma single (hu : Aperture.qualifies c V U) (hn : 1 ≤ n) (hp : Budget V (24*n) c.P g)
    (hx : Light U c.P g x) (q : Probe) (hq : q.order ≤ n) :
    Aperture.best q.order ≤ (V-land U g x/10)*q.level c U := by
  rcases le_or_gt (V*q.level c U) (23*n) with h|h
  · have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hr : InRange c V g U {q} :=
      Or.inl ⟨23*n,24*n,by linarith only [hn'],by linarith only [hn'],hp,
        by simpa using h⟩
    obtain ⟨Y,hy,ha,_,hb⟩ := common c hu hr hx
    have hh := Aperture.lower hy (show 1 ≤ q.order from Nat.succ_pos _)
    rw [ha] at hh
    exact hh.trans (hb q rfl)
  · exact Pareto.high c hu hn hx q hq h

theorem individual (hv : 0 < V) (hn : 1 ≤ n) (hp : 10*V*n ≤ c.P^2) :
    ∃ g, 0 < g ∧ ∀ U, Aperture.qualifies c V U →
      ∃ x, Light U c.P g x ∧ ∀ q : Probe, q.order ≤ n →
        Aperture.best q.order ≤ (V-land U g x/10)*q.level c U ∧
        land U g x*(V*q.level c U) ≤ 10*V*(V*q.level c U-Aperture.best q.order) ∧
        (V*q.level c U = Aperture.best q.order → U ∩ strip x (x+g) = ∅) := by
  obtain ⟨g,hg⟩ := single_width c hv hn hp
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨g,hg.1,fun U hu => ?_⟩
  obtain ⟨x,hx⟩ := light_exists hu.1.base (within c (by linarith only [hn']) hg)
  refine ⟨x,hx,fun q hq => ?_⟩
  have h := single c hu hn hg hx q hq
  have hl : land U g x*(V*q.level c U) ≤ 10*V*(V*q.level c U-Aperture.best q.order) := by
    linarith only [mul_le_mul_of_nonneg_left h hv.le]
  refine ⟨h,hl,fun he => c.empty_strip hu.1 hx ?_⟩
  rw [he,sub_self,mul_zero] at hl
  apply le_of_mul_le_mul_right _ (Aperture.positive (show 1 ≤ q.order from Nat.succ_pos _))
  rwa [zero_mul]

/-- Prices for a family can carry different ranks and different indices. -/
def prices (V : ℝ) (U : Region) (J : Set Probe) (q : J) := V*q.val.level c U

def optimum (V : ℝ) (J : Set Probe) (f : (J → ℝ) → ℝ) :=
  sInf {y | ∃ W, Aperture.qualifies c V W ∧ f (prices c V W J) = y}

theorem objective (hu : Aperture.qualifies c V U) (hr : InRange c V g U J)
    (hx : Light U c.P g x) (f : (J → ℝ) → ℝ) (hf : Monotone f)
    (hs : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ w : J → ℝ, f (a • w) = a*f w) :
    land U g x * f (prices c V U J) ≤
      10*V*(f (prices c V U J)-optimum c V J f) ∧
    (0 < f (prices c V U J) → f (prices c V U J) = optimum c V J f →
      U ∩ strip x (x+g) = ∅) := by
  have hv : 0 < V := hu.2 ▸ hu.1.base.pos
  have hv' : 0 < 10*V := by positivity
  let t := 1-land U g x/(10*V)
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_iff₀ hv').mpr
    (by linarith only [land_le c hu.1 hx,hu.2,hv]))
  have ht' : t ≤ 1 :=
    sub_le_self _ (div_nonneg (show 0 ≤ land U g x from measureReal_nonneg) hv'.le)
  obtain ⟨W,hw,hi⟩ := improve c hu hr hx
  have hl : prices c V W J ≤ t • prices c V U J := by
    intro q
    change V*q.val.level c W ≤ t*(V*q.val.level c U)
    rw [mul_left_comm t V]
    exact mul_le_mul_of_nonneg_left (hi q.val q.property).2 hv.le
  have hh : optimum c V J f ≤ f (prices c V W J) := by
    unfold optimum
    refine csInf_le ⟨f 0,?_⟩ ⟨W,hw,rfl⟩
    rintro y ⟨Y,hy,rfl⟩
    exact hf fun q => mul_nonneg hv.le (q.val.nonnegative c hy.1)
  have he := hh.trans (hf hl)
  rw [hs t ht ht'] at he
  have h₀ : land U g x * f (prices c V U J) ≤
      10*V*(f (prices c V U J)-optimum c V J f) := by
    have h := mul_le_mul_of_nonneg_left he hv'.le
    rw [← mul_assoc,show 10*V*t = 10*V-land U g x by
      unfold t
      rw [mul_sub,mul_one,mul_div_cancel₀ _ hv'.ne']] at h
    linarith only [h]
  refine ⟨h₀,fun hp heq => c.empty_strip hu.1 hx ?_⟩
  rw [← heq,sub_self,mul_zero] at h₀
  apply le_of_mul_le_mul_right _ hp
  rwa [zero_mul]

end FlatContainers.Plane.Roll.Pareto
#print axioms FlatContainers.Plane.Roll.Pareto.single
#print axioms FlatContainers.Plane.Roll.Pareto.individual
#print axioms FlatContainers.Plane.Roll.Pareto.objective
