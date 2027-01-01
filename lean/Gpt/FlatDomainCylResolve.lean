import Gpt.FlatDomainSobPhysical
import Gpt.FlatDomainCylFK

/-!
Direct minimization for a complex variational form with a closed
gradient graph and compact wave sublevels. The ambient space may
include unused directions.
-/
noncomputable section
namespace FlatContainers.Variational.Form
open Real MeasureTheory Set Filter Sob Plane.Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {j n : ℕ} {a : ℝ} {T : Form X Y}

structure CompactGraph (T : Form X Y) : Prop where
  trials : ∀ j, (T.admissible j).Nonempty
  closed : IsClosed (T.link.range : Set (X × Y))
  rellich : ∀ (u : ℕ → T.domain) (C : ℝ), (∀ m, ‖(u m).val‖ ≤ 1) →
    (∀ m, ‖T.gradient (u m)‖^2 ≤ C) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun m => (u (φ m)).val)

namespace CompactGraph
variable (h : T.CompactGraph)
include h

lemma ordered (hj : j ≤ n) : T.level j ≤ T.level n := by
  apply le_csInf (h.trials n)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rintro a ⟨hp,R,hr,he⟩
  let A := (Plane.Dirichlet.join j k).symm.toLinearMap.comp (LinearMap.inl ℂ (Coeff j) (Coeff k))
  apply T.minmax
  refine ⟨hp,R.comp A,?_,fun x => he _⟩
  intro x y heq
  have hh : (x,(0:Coeff k)) = (y,0) := (Plane.Dirichlet.join j k).symm.injective (hr heq)
  exact congrArg Prod.fst hh

lemma nonneg (j : ℕ) : 0 ≤ T.level j := le_csInf (h.trials j) (fun _ ha => ha.1)

variable [CompleteSpace X] [CompleteSpace Y]

lemma limit {u : ℕ → T.domain} (hs : CauchySeq (fun m => (u m).val))
    (hg : CauchySeq (fun m => T.gradient (u m))) :
    ∃ v, Tendsto u atTop (𝓝 v) ∧ Tendsto (fun m => T.gradient (u m)) atTop (𝓝 (T.gradient v)) := by
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hs
  obtain ⟨g,hl⟩ := cauchySeq_tendsto_of_complete hg
  have hm : (v,g) ∈ T.link.range := h.closed.mem_of_tendsto (hv.prodMk_nhds hl)
    (Eventually.of_forall fun m => LinearMap.mem_range_self T.link (u m))
  obtain ⟨w,hw⟩ := hm
  have he : w.val = v := congrArg Prod.fst hw
  have he' : T.gradient w = g := congrArg Prod.snd hw
  rw [← he] at hv
  rw [← he'] at hl
  exact ⟨w,tendsto_subtype_rng.mpr hv,hl⟩

theorem minimum (W : Submodule ℂ T.domain) (hc : IsClosed (W : Set T.domain))
    (hn : ∃ u ∈ W, u ≠ 0) :
    ∃ u ∈ W, ‖u‖ = 1 ∧ ∀ v ∈ W, ‖T.gradient u‖^2*‖v‖^2 ≤ ‖T.gradient v‖^2 := by
  let r := sInf (Direct.energies T.gradient W)
  obtain ⟨u,hu,h1,hb,hl⟩ := Direct.minimizing T.gradient W hn
  obtain ⟨φ,hφ,hs⟩ := h.rellich u (r+1) (fun m => (h1 m).le) hb
  have hs' : CauchySeq (u ∘ φ) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hs ⊢
    exact hs
  have he : Tendsto (fun n => ‖T.gradient (u (φ n))‖^2) atTop (𝓝 r) := hl.comp hφ.tendsto_atTop
  have hg := Direct.gradient_cauchy (Direct.lower T.gradient W) (u ∘ φ)
    (fun m => hu _) (fun m => h1 _) hs' he
  obtain ⟨v,hv,hg'⟩ := h.limit (u := u ∘ φ) hs hg
  refine ⟨v,hc.mem_of_tendsto hv (Eventually.of_forall fun m => hu _),?_,?_⟩
  · exact tendsto_nhds_unique hv.norm (tendsto_const_nhds.congr (fun m => (h1 _).symm))
  · have hh : ‖T.gradient v‖^2 = r := tendsto_nhds_unique (hg'.norm.pow 2) he
    rw [hh]
    exact Direct.lower T.gradient W

end CompactGraph
end FlatContainers.Variational.Form
#print axioms FlatContainers.Variational.Form.CompactGraph.minimum
end


/-!
Adjoin one weak mode. The price of the enlarged subspace is bounded
directly by the old price and the new mode, with no counting hypothesis.
-/
noncomputable section
namespace FlatContainers.Variational.Form
open Real MeasureTheory Set Filter Sob Plane.Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {j n : ℕ} {a : ℝ} {T : Form X Y}

structure Flag (T : Form X Y) (n : ℕ) where
  B : Coeff n →ₗ[ℂ] T.domain
  ortho : ∀ x, ‖B x‖ = ‖x‖
  weak : ∀ x v, ⟪T.gradient (B x),T.gradient v⟫_ℂ =
    ⟪B (diag (prefixV T.level n) x),v⟫_ℂ

namespace Flag
open Plane.Dirichlet.Initial (head tail norm_split)
variable (b : Flag T n)

def basis : Coeff n →ₗᵢ[ℂ] X := ⟨T.domain.subtype.comp b.B,b.ortho⟩

lemma energy (x : Coeff n) :
    ‖T.gradient (b.B x)‖^2 = (⟪diag (prefixV T.level n) x,x⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),b.weak]
  exact congrArg Complex.re (b.basis.inner_map_map _ _)

def lower : Prop := ∀ v ∈ b.B.rangeᗮ, T.level n * ‖v‖^2 ≤ ‖T.gradient v‖^2

lemma zero : ∃ b : Flag T 0, b.lower := by
  let b : Flag T 0 := ⟨0,fun x => by
    rw [Subsingleton.elim x (0 : Coeff 0)]; simp,by simp⟩
  have he : T.level 0 ≤ 0 := T.minmax
    ⟨le_rfl,0,fun _ _ _ => Subsingleton.elim _ _,by simp⟩
  exact ⟨b,fun v _ => (mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _)).trans (sq_nonneg _)⟩

lemma hit (ha : a ∈ T.admissible (n+1)) :
    ∃ v ∈ b.B.rangeᗮ, ‖v‖ = 1 ∧ ‖T.gradient v‖^2 ≤ a := by
  obtain ⟨_,R,hr,he⟩ := ha
  have hd : Module.finrank ℂ b.B.range < Module.finrank ℂ (Coeff (n+1)) := by
    refine lt_of_le_of_lt (LinearMap.finrank_range_le b.B) ?_
    simp [Coeff]
  let : FiniteDimensional ℂ b.B.range := LinearMap.finiteDimensional_range b.B
  obtain ⟨x,hx,h1⟩ := Direct.orthogonal_unit R hr b.B.range hd
  exact ⟨R x,hx,h1,(he x).trans_eq (by rw [h1]; ring)⟩

variable (u : T.domain)
def adjoin : Coeff (n+1) →ₗ[ℂ] T.domain :=
  (b.B.comp (head n)) + (tail n).smulRight u

lemma head_diag (x : Coeff (n+1)) :
    head n (diag (prefixV T.level (n+1)) x) =
    diag (prefixV T.level n) (head n x) := rfl

lemma tail_diag (x : Coeff (n+1)) :
    tail n (diag (prefixV T.level (n+1)) x) = (T.level (n+1) : ℂ)*tail n x := rfl

lemma nested : b.B.range ≤ (b.adjoin u).range := by
  rintro _ ⟨x,rfl⟩
  let y : Coeff (n+1) := WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (n+1) => ℂ) (fun i => x i) 0)
  have he : head n y = x := by
    ext i : 1
    change Fin.snoc (α := fun _ : Fin (n+1) => ℂ) (fun i => x i) (0 : ℂ) i.castSucc = x i
    rw [Fin.snoc_castSucc]
  have hz : tail n y = 0 := Fin.snoc_last (α := fun _ : Fin (n+1) => ℂ) (0:ℂ) (fun i => x i)
  refine ⟨y,?_⟩
  change b.B (head n y) + tail n y • u = _
  rw [he,hz,zero_smul,add_zero]

lemma adjoin_norm (hp : u ∈ b.B.rangeᗮ) (h1 : ‖u‖ = 1) (x : Coeff (n+1)) :
    ‖(b.adjoin u x)‖ = ‖x‖ := by
  have hh : ⟪(b.B (head n x)),u⟫_ℂ = 0 :=
    (b.B.range.mem_orthogonal u).mp hp _ (LinearMap.mem_range_self b.B _)
  have hu : ‖u‖ = 1 := h1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(b.B (head n x)) + tail n x • u‖ ^ 2 = _
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,hh,b.ortho,norm_smul,hu,norm_split x]
  simp

lemma adjoin_weak
    (hw : ∀ v, ⟪T.gradient u,T.gradient v⟫_ℂ = (T.level (n+1) : ℂ) * ⟪u,v⟫_ℂ)
    (x : Coeff (n+1)) (v : T.domain) :
    ⟪T.gradient (b.adjoin u x),T.gradient v⟫_ℂ =
      ⟪(b.adjoin u (diag (prefixV T.level (n+1)) x)),v⟫_ℂ := by
  change ⟪T.gradient (b.B (head n x) + tail n x • u),T.gradient v⟫_ℂ =
    ⟪(b.B (head n (diag (prefixV T.level (n+1)) x))) + tail n (diag (prefixV T.level (n+1)) x) • u,v⟫_ℂ
  rw [map_add,map_smul,inner_add_left,inner_smul_left,hw,inner_add_left,inner_smul_left,
    head_diag,tail_diag,map_mul,Complex.conj_ofReal]
  have he := b.weak (head n x) v
  change ⟪T.gradient (b.B (head n x)),T.gradient v⟫_ℂ = _ at he
  rw [he]
  ring

def extend (hp : u ∈ b.B.rangeᗮ) (h1 : ‖u‖ = 1)
    (hw : ∀ v, ⟪T.gradient u,T.gradient v⟫_ℂ = (T.level (n+1) : ℂ) * ⟪u,v⟫_ℂ) :
    Flag T (n+1) :=
  ⟨b.adjoin u,b.adjoin_norm u hp h1,b.adjoin_weak u hw⟩


lemma adjoin_price (h : T.CompactGraph) (hp : u ∈ b.B.rangeᗮ) (h1 : ‖u‖ = 1)
    (ht : T.level n ≤ ‖T.gradient u‖^2) :
    ‖T.gradient u‖^2 ∈ T.admissible (n+1) := by
  let J : Coeff (n+1) →ₗᵢ[ℂ] T.domain := ⟨b.adjoin u,b.adjoin_norm u hp h1⟩
  refine ⟨sq_nonneg _,b.adjoin u,J.injective,?_⟩
  intro x
  have hh : ⟪T.gradient (b.B (head n x)),T.gradient u⟫_ℂ = 0 :=
    (b.weak _ u).trans ((b.B.range.mem_orthogonal u).mp hp _
      (LinearMap.mem_range_self b.B _))
  have he : ‖T.gradient (b.B (head n x))‖^2 ≤ ‖T.gradient u‖^2 * ‖head n x‖^2 := by
    rw [b.energy]
    exact first_order (sq_nonneg _) (fun i =>
      ⟨h.nonneg _,(h.ordered i.isLt).trans ht⟩) _
  rw [b.adjoin_norm u hp h1,norm_split x]
  change ‖T.gradient (b.B (head n x) + tail n x • u)‖^2 ≤ _
  rw [map_add,map_smul,norm_add_sq (𝕜 := ℂ),inner_smul_right,hh,norm_smul,mul_pow,
    mul_zero,map_zero]
  linarith only [he]

end Flag
end FlatContainers.Variational.Form
#print axioms FlatContainers.Variational.Form.Flag.adjoin_price
end


/-!
The initial weak flag exists on every twisted cylinder of finite
positive area, with the levels given by its own variational prices.
-/
noncomputable section
namespace FlatContainers.Variational.Form
open Real MeasureTheory Set Filter Sob Plane.Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace

variable {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {j n : ℕ} {a : ℝ} {T : Form X Y}

variable [CompleteSpace X] [CompleteSpace Y]

theorem CompactGraph.resolved (h : T.CompactGraph) (n : ℕ) :
    ∃ b : Flag T n, b.lower := by
  induction n with
  | zero => exact Flag.zero
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨a,ha⟩ := h.trials (n+1)
    obtain ⟨w,hw,hw1,_⟩ := b.hit ha
    have hn : ∃ v ∈ b.B.rangeᗮ, v ≠ 0 := ⟨w,hw,by intro h; simp [h] at hw1⟩
    obtain ⟨u,hp,h1,hm⟩ := h.minimum b.B.rangeᗮ b.B.range.isClosed_orthogonal hn
    have ht := hb u hp
    rw [h1,one_pow,mul_one] at ht
    have he : ‖T.gradient u‖^2 = T.level (n+1) := by
      refine le_antisymm ?_ (T.minmax (b.adjoin_price u h hp h1 ht))
      apply le_csInf (h.trials _)
      intro a ha
      obtain ⟨v,hv,hv1,he⟩ := b.hit ha
      have hh := hm v hv
      rw [hv1,one_pow,mul_one] at hh
      exact hh.trans he
    have hi : ∀ w ∈ b.B.range, ∃ z ∈ b.B.range, ∀ v, ⟪T.gradient w,T.gradient v⟫_ℂ =
        ⟪z,v⟫_ℂ := by
      rintro _ ⟨x,rfl⟩
      exact ⟨_,LinearMap.mem_range_self b.B _,b.weak x⟩
    let : FiniteDimensional ℂ b.B.range := LinearMap.finiteDimensional_range b.B
    have hw' : ∀ v, ⟪T.gradient u,T.gradient v⟫_ℂ =
        (T.level (n+1) : ℂ) * ⟪u,v⟫_ℂ := by
      rw [← he]
      have he₀ : ‖T.gradient u‖^2*‖u‖^2 = ‖T.gradient u‖^2 := by rw [h1,one_pow,mul_one]
      exact weak_complement (r := ‖T.gradient u‖^2) hm hp he₀ hi
    refine ⟨b.extend u hp h1 hw',?_⟩
    intro v hv'
    rw [← he]
    exact hm v (Submodule.orthogonal_le (b.nested u) hv')

end FlatContainers.Variational.Form

namespace FlatContainers.Plane.Roll.Deck
open MeasureTheory Set Filter Variational Sob Dirichlet
open scoped ENNReal Pointwise Topology InnerProductSpace

variable (c : Deck) {U : Region}

theorem compact (hu : c.Opened U) : (c.form U).CompactGraph := by
  have he : (c.form U).link.range = c.closed U := by
    ext p
    constructor
    · rintro ⟨v,rfl⟩
      exact c.grad_mem v
    · intro hp
      let v : c.space U := ⟨p.1,dom_iff.mpr ⟨p.2,hp⟩⟩
      exact ⟨v,Prod.ext rfl (c.grad_eq (v := v) hp)⟩
  exact ⟨c.trials hu.per hu.base,by rw [he]; exact (c.tests U).isClosed_topologicalClosure,
    c.rellich hu⟩

theorem initial (hu : c.Opened U) (n : ℕ) :
    ∃ b : (c.form U).Flag n, b.lower := (c.compact hu).resolved n

end FlatContainers.Plane.Roll.Deck
#print axioms FlatContainers.Variational.Form.CompactGraph.resolved
#print axioms FlatContainers.Plane.Roll.Deck.initial
