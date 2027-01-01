import Gpt.FlatDomainWideMarks
import Gpt.FlatDomainWideMid

/-!
Comparison with the arithmetic ladder on the longer range of areas.
The only remaining Euclidean input consists of estimates on planar
openings. The initial two bounds come from smooth trial spaces.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll Gauge
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {E s : ℝ} {k : ℕ}


namespace Control
variable {L : Ladder} {D : ℝ → ℝ} {ρ : ℝ} (b : Control L D ρ)
include b

theorem below_one (g : Stock L) {s E : ℝ} (he : 4 < E) (hs : 0.97 ≤ s) (hs' : s ≤ 1) :
    L.moment s E < weyl.moment s E := by
  by_cases hk₀ : L.n E = 0
  · rw [Ladder.at_zero hk₀]
    have hw : weyl.z 0 < E := by simpa [weyl_z] using he
    exact (Real.rpow_pos_of_pos (sub_pos.mpr hw) s).trans_le (weyl.term hw.le s)
  by_cases hk : 2000 ≤ L.n E
  · exact (g.big_at (Or.inr hk)).order b g hs hs'
  exact moderate he.le hs hs' (by omega) (g.mid _ (by omega))

theorem conclusion (h : Start L) : Comparison L := by
  have g := b.stock h
  have hd : Discrete L := by
    intro E he s hs
    rcases le_total s 1 with hs'|hs'
    · exact b.below_one g he hs hs'
    have hh := b.below_one g he (s:=1) (by norm_num) le_rfl
    rw [Ladder.moment_one,Ladder.moment_one] at hh
    exact Ladder.large_powers (by linarith) hs' (fun t ht => g.first t ht.1) hh
  refine ⟨fun _ hk => b.modest (by omega),hd,?_,fun N hn => blocks (g.growth b) g.first hn⟩
  intro E he s hs
  refine ⟨?_,weyl_classic he (by linarith)⟩
  rcases le_or_gt E 4 with hE|hE
  · have hh : L.n E = 0 := Nat.eq_zero_of_le_zero (L.n_le.mpr (hE.trans_lt (by linarith only [h.first])))
    rw [Ladder.at_zero hh]
    exact weyl.moment_pos _ _
  exact (hd E hE s hs).le

end Control

theorem comparison (g : Euclidean) (ho : c.Opened U) (hp : Long c U) :
    Comparison (envelope ho (scale_pos ho)) :=
  (physical g ho hp).conclusion (opening ho hp)

theorem prefix_bound (g : Euclidean) (ho : c.Opened U) (hp : Long c U) (hk : 6 ≤ k) :
    2*k*(k+1:ℝ)+0.15*k*√(k:ℝ) ≤ (envelope ho (scale_pos ho)).pre k :=
  (physical g ho hp).modest hk

open FlatContainers.Phase.Matrix (response available optimum exact_min)
variable {d : ℕ}

theorem global (g : Euclidean) (ho : c.Opened U)
    (hp : Long c U) (hd : 1 ≤ d)
    {y : ℕ → ℝ} (hy : y ∈ available c U (volumeScale c U) d)
    (hs : 0.97 ≤ s) (he : 0 < E) :
    response y s E ≤ d*weyl.moment s E ∧
    d*weyl.moment s E < d*classic s E ∧
    (4 < E → response y s E < d*weyl.moment s E) := by
  have h := comparison g ho hp
  have hh := (optimum ho (scale_pos ho) hd (s:=s) (by linarith) E).2 ⟨y,hy,rfl⟩
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨h₀,h₁⟩ := h.riesz E he s hs
  exact ⟨hh.trans (mul_le_mul_of_nonneg_left h₀ hd'.le),mul_lt_mul_of_pos_left h₁ hd',
    fun ht => hh.trans_lt (mul_lt_mul_of_pos_left (h.strict E ht s hs) hd')⟩

theorem simultaneous (g : Euclidean) (ho : c.Opened U)
    (hp : Long c U) {N : ℕ} (hn : 2^20 ≤ N) :
    ∃ A : Finset ℕ, Blocks (envelope ho (scale_pos ho)) N A ⌈√(N:ℝ)/512⌉₊ ∧
    ∀ x ∈ A, ∀ j ∈ run ⌈√(N:ℝ)/512⌉₊ x, ∀ d : ℕ, 1 ≤ d →
    ∀ y ∈ available c U (volumeScale c U) d,
      (∀ i : ℕ, j-1 ≤ i/d → 4*((j:ℝ)+√(N:ℝ)/512) < y i) ∧
      ∀ b : ℝ, j ≤ b → b ≤ (j:ℝ)+√(N:ℝ)/512 →
      ∀ s : ℝ, 0 ≤ s → response y s (4*b) < d*weyl.moment s (4*b) := by
  obtain ⟨A,hA⟩ := (comparison g ho hp).families N hn
  refine ⟨A,hA,fun x hx j hj d hd y hy => ⟨?_,?_⟩⟩
  · intro i hi
    exact (hA.individual _ hx _ hj).trans_le (((envelope ho (scale_pos ho)).ordered hi).trans
      ((exact_min ho (scale_pos ho) hd).2 hy i))
  intro b hb hb' s hs
  have hh := (optimum ho (scale_pos ho) hd hs (4*b)).2 ⟨y,hy,rfl⟩
  exact hh.trans_lt (mul_lt_mul_of_pos_left
    (hA.simultaneous _ hx _ hj b hb hb' s hs) (Nat.cast_pos.mpr hd))


end FlatContainers.Phase.Wide


#print axioms FlatContainers.Phase.Wide.comparison
#print axioms FlatContainers.Phase.Wide.prefix_bound
#print axioms FlatContainers.Phase.Wide.global
#print axioms FlatContainers.Phase.Wide.simultaneous

