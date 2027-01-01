import Gpt.FlatDomainPhaseMatrix
import Gpt.FlatDomainPhaseMain

/-!
The spectral comparison is uniform even under independent choices of
a unitary system at each rank. The resulting list need not be ordered.
These sums are finite for every such choice.
-/
noncomputable section
namespace FlatContainers.Phase.Matrix
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

def contribution (s E z : ℝ) := if z ≤ E then (E-z)^s else 0

def response (y : ℕ → ℝ) (s E : ℝ) := ∑' i, contribution s E (y i)

lemma anti {x y s : ℝ} (hs : 0 ≤ s) (h : x ≤ y) (E : ℝ) :
    contribution s E y ≤ contribution s E x := by
  by_cases hy : y ≤ E
  · rw [contribution,contribution,ite_eq_left hy,ite_eq_left (h.trans hy)]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hy) (sub_le_sub_left h _) hs
  rw [contribution,ite_eq_right hy,contribution]
  split
  · exact Real.rpow_nonneg (by linarith) _
  exact le_rfl

variable {d : ℕ} {c : Deck} {U : Region} {v s E : ℝ}

lemma repeated (hd : 1 ≤ d) (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (k*d), f (i/d) = d*∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ,mul_add]
    congr 1
    calc
      _ = ∑ _ ∈ Finset.range d, f k := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [add_comm,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt (Finset.mem_range.mp hi),
          zero_add]
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

lemma finite (L : Ladder) (hd : 1 ≤ d) (y : ℕ → ℝ)
    (hy : ∀ i, L.z (i/d) ≤ y i) (s E : ℝ) :
    response y s E = ∑ i ∈ Finset.range (L.n E*d), contribution s E (y i) := by
  apply tsum_eq_sum
  intro i hi
  have hn : L.n E ≤ i/d := not_lt.mp (fun h => hi
    (Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mp h)))
  exact ite_eq_right (((L.n_le.mp hn).trans_le (hy i)).not_ge)

lemma response_repeat (L : Ladder) (hd : 1 ≤ d) (s E : ℝ) :
    response (fun i => L.z (i/d)) s E = d*L.moment s E := by
  rw [finite L hd _ (fun _ => le_rfl),repeated hd _ (fun i => contribution s E (L.z i))]
  apply congrArg ((d:ℝ)*·)
  exact Finset.sum_congr rfl fun i hi => ite_eq_left (L.lt_n.mp (Finset.mem_range.mp hi))

theorem optimum (ho : c.Opened U) (hv : 0 < v) (hd : 1 ≤ d)
    (hs : 0 ≤ s) (E : ℝ) :
    IsGreatest ((fun y => response y s E) '' available c U v d)
      (d*(envelope ho hv).moment s E) := by
  obtain ⟨hl,hu⟩ := exact_min ho hv hd
  refine ⟨⟨_,hl,response_repeat _ hd s E⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  change response y s E ≤ d*(envelope ho hv).moment s E
  rw [← response_repeat _ hd,finite (envelope ho hv) hd y (hu hy),
    finite (envelope ho hv) hd _ (fun _ => le_rfl)]
  exact Finset.sum_le_sum (fun i _ => anti hs (hu hy i) _)

theorem global (g : Euclidean) (gd : EuclideanDiscrete) (ho : c.Opened U)
    (hp : 65*area (c.slit U 0) ≤ c.P^2) (hd : 1 ≤ d)
    {y : ℕ → ℝ} (hy : y ∈ available c U (volumeScale c U) d)
    (hs : 0.97 ≤ s) (he : 0 < E) :
    response y s E ≤ d*weyl.moment s E ∧
    d*weyl.moment s E < d*classic s E ∧
    (4 < E → response y s E < d*weyl.moment s E) := by
  have h := comparison g gd ho hp
  have hh := (optimum ho (scale_pos ho) hd (s:=s) (by linarith) E).2 ⟨y,hy,rfl⟩
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨h₀,h₁⟩ := h.riesz E he s hs
  exact ⟨hh.trans (mul_le_mul_of_nonneg_left h₀ hd'.le),mul_lt_mul_of_pos_left h₁ hd',
    fun ht => hh.trans_lt (mul_lt_mul_of_pos_left (h.strict E ht s hs) hd')⟩

theorem simultaneous (g : Euclidean) (gd : EuclideanDiscrete) (ho : c.Opened U)
    (hp : 65*area (c.slit U 0) ≤ c.P^2) {N : ℕ} (hn : 2^20 ≤ N) :
    ∃ A : Finset ℕ, Blocks (envelope ho (scale_pos ho)) N A ⌈√(N:ℝ)/512⌉₊ ∧
    ∀ x ∈ A, ∀ j ∈ run ⌈√(N:ℝ)/512⌉₊ x, ∀ d : ℕ, 1 ≤ d →
    ∀ y ∈ available c U (volumeScale c U) d,
      (∀ i : ℕ, j-1 ≤ i/d → 4*((j:ℝ)+√(N:ℝ)/512) < y i) ∧
      ∀ b : ℝ, j ≤ b → b ≤ (j:ℝ)+√(N:ℝ)/512 →
      ∀ s : ℝ, 0 ≤ s → response y s (4*b) < d*weyl.moment s (4*b) := by
  obtain ⟨A,hA⟩ := (comparison g gd ho hp).families N hn
  refine ⟨A,hA,fun x hx j hj d hd y hy => ⟨?_,?_⟩⟩
  · intro i hi
    exact (hA.individual _ hx _ hj).trans_le (((envelope ho (scale_pos ho)).ordered hi).trans
      ((exact_min ho (scale_pos ho) hd).2 hy i))
  intro b hb hb' s hs
  have hh := (optimum ho (scale_pos ho) hd hs (4*b)).2 ⟨y,hy,rfl⟩
  exact hh.trans_lt (mul_lt_mul_of_pos_left
    (hA.simultaneous _ hx _ hj b hb hb' s hs) (Nat.cast_pos.mpr hd))

end FlatContainers.Phase.Matrix
#print axioms FlatContainers.Phase.Matrix.optimum
#print axioms FlatContainers.Phase.Matrix.global
#print axioms FlatContainers.Phase.Matrix.simultaneous
