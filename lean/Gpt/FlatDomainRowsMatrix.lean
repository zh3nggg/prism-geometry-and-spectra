import Gpt.FlatDomainRowsFlow

/-!
Lift the mass on pairs of layers to individual rows. The source
and target multiplicities enter symmetrically. Splitting is applied
before subtraction so that only nonnegative series need regrouping.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

def Totals (a f : ℕ → ℝ) (s t : ℝ) :=
  HasSum f s ∧ HasSum (fun j => f j*a j) t

namespace Totals
variable {f g : ℕ → ℝ} {w x y z : ℝ}

lemma difference (hf : Totals a f w x) (hg : Totals a g y z) :
    Totals a (fun j => f j-g j) (w-y) (x-z) :=
  ⟨hf.1.sub hg.1,by simpa only [sub_mul] using hf.2.sub hg.2⟩

lemma centered (hf : Totals a f w x) (y : ℝ) :
    HasSum (fun j => (a j-y)*f j) (x-w*y) :=
  (hf.2.sub (hf.1.mul_right y)).congr_fun fun _ => by ring

end Totals

namespace Spectrum
variable (h : Spectrum a) (hd : 0 < d) (hs : Scan d a)

def expand (f : ℕ → ℝ) (i j : ℕ) :=
  f (h.label j)/h.count (h.label j)/h.count (h.label i)

lemma spread {f : ℕ → ℝ} {s : ℝ} (hf : Totals h.value f s t)
    (hp : ∀ i, 0 ≤ f i) (i : ℕ) :
    Totals a (h.expand f i) (s/h.count (h.label i)) (t/h.count (h.label i)) := by
  constructor
  · unfold expand
    simpa only [div_eq_mul_inv] using
      (h.split_sum hf.1 hp).mul_right (h.count (h.label i))⁻¹
  have hh := (h.split_sum hf.2
    (fun j => mul_nonneg (hp j) (h.1 (h.start j)).le)).mul_right (h.count (h.label i))⁻¹
  rw [div_eq_mul_inv]
  refine hh.congr_fun (fun j => ?_)
  rw [h.constant (h.belongs j),expand]
  simp only [div_eq_mul_inv]
  ring

def flow (i : ℕ) := h.expand ((h.layers hd hs).send (h.label i)) i

lemma upward : Ladder.PointsUp a (h.flow hd hs) := by
  intro i j
  let B := h.layers hd hs
  have hh := B.send_nonneg (h.label i) (h.label j)
  refine ⟨div_nonneg (div_nonneg hh (h.multiplicity _).le) (h.multiplicity _).le,?_⟩
  intro he
  have hl : h.label i < h.label j := by
    by_contra! hji
    apply he
    unfold flow expand
    rw [Layers.early _ hji,zero_div,zero_div]
  rw [h.constant (h.belongs i),h.constant (h.belongs j)]
  exact B.rise hl

lemma row (i : ℕ) : Totals a (Ladder.net (h.flow hd hs) i) d ((d+4)*a i) := by
  let B := h.layers hd hs
  let n := h.label i
  have h₁ : Totals h.value (B.send n) (B.seed n) (B.seed n*B.root (n+1)) :=
    B.outgoing n
  have h₂ : Totals h.value (fun j => B.send j n) (B.share n*(d*B.N n)) (B.share n*B.total n) :=
    B.incoming n
  have hh := (h.spread h₁ (B.send_nonneg n) i).difference
    (h.spread h₂ (fun j => B.send_nonneg j n) i)
  have he : Ladder.net (h.flow hd hs) i =
      fun j => h.expand (B.send n) i j - h.expand (fun k => B.send k n) i j := by
    funext j
    unfold Ladder.net flow expand
    rw [div_right_comm ((h.layers hd hs).send (h.label j) (h.label i))]
  have hk : B.k n = h.count (h.label i) := rfl
  have hx : B.x n = a i := (h.constant (h.belongs i)).symm
  obtain ⟨hm,hc⟩ := B.both n
  have h₃ : B.seed n*B.root (n+1)-B.share n*B.total n = (d+4)*a i*B.k n := by
    rw [← hx]
    linarith only [hc]
  rw [he]
  rw [div_sub_div_same,div_sub_div_same,hm,h₃,← hk,mul_div_cancel_right₀ _ (B.count n).ne',
    mul_div_cancel_right₀ _ (B.count n).ne'] at hh
  exact hh

end Spectrum
end FlatContainers.Riesz.Reconstruction
end


/-!
Numerical matrix inequalities and equalities in any positive
real dimension. Only diagonal moment information is imposed.
-/
noncomputable section
namespace FlatContainers.Riesz.Reconstruction
open Real Set Filter Topology

variable {a : ℕ → ℝ} {d t u : ℝ} {i j m n : ℕ}

structure Data (d : ℝ) (a : ℕ → ℝ) where
  C : ℕ → ℕ → ℝ
  positive : ∀ i j, 0 ≤ C i j
  symmetric : ∀ i j, C i j = C j i
  first : ∀ i, HasSum (fun j => (a j-a i)*C i j) d
  second : ∀ i, ∃ t : ℝ, HasSum (fun j => (a j-a i)^2*C i j) t ∧ t ≤ 4*a i

def Full (d : ℝ) (a : ℕ → ℝ) :=
  ∃ M : Data d a, (∀ i, HasSum (fun j => (a j-a i)^2*M.C i j) (4*a i)) ∧
    ∀ i j, a i = a j → M.C i j = 0

namespace Data
variable (M : Data d a)

def term (n i j : ℕ) :=
  if j < n then (a n-a i)*(a n-a j)*(a j-a i)*M.C i j else 0

lemma point (h : Monotone a) (hi : i < n) (j : ℕ) :
    (a n-a i)^2*((a j-a i)*M.C i j) ≤
      (a n-a i)*((a j-a i)^2*M.C i j)+M.term n i j := by
  rcases lt_or_ge j n with hj|hj
  · rw [term,ite_eq_left hj]
    exact le_of_eq (by ring)
  rw [term,ite_eq_right (not_lt.mpr hj)]
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr (h hi.le)) (sub_nonneg.mpr (h hj)))
    (mul_nonneg (sub_nonneg.mpr (h (hi.le.trans hj))) (M.positive i j))
  linarith only [he]

lemma row (h : Monotone a) (hi : i < n) :
    poly d (a i) (a n) ≤ ∑ j ∈ Finset.range n, M.term n i j := by
  have hc : HasSum (M.term n i) (∑ j ∈ Finset.range n, M.term n i j) := by
    refine hasSum_sum_of_ne_finset_zero (fun j hj => ?_)
    rw [term,ite_eq_right (by simpa using hj)]
  obtain ⟨t,ht,ht'⟩ := M.second i
  have h₀ := hasSum_le (M.point h hi) ((M.first i).mul_left ((a n-a i)^2))
    ((ht.mul_left (a n-a i)).add hc)
  unfold poly
  linarith only [h₀,mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr (h hi.le))]

lemma cancel (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, M.term n i j) = 0 := by
  have he : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, M.term n i j) =
      -(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, M.term n i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [term,term,ite_eq_left (Finset.mem_range.mp hi),ite_eq_left (Finset.mem_range.mp hj),
      M.symmetric i j]
    ring
  linarith only [he]

include M in
theorem scan (h : Monotone a) : Scan d a := by
  intro n
  exact (Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => M.row h (Finset.mem_range.mp hi))).trans_eq (M.cancel n)

end Data

theorem realize_matrix {F : ℕ → ℕ → ℝ} (hf : Ladder.PointsUp a F)
    (hm : ∀ i, Totals a (Ladder.net F i) d ((d+4)*a i)) :
    ∃ M : Data d a, M.C = Ladder.matrix a F ∧
      (∀ i, HasSum (fun j => (a j-a i)^2*M.C i j) (4*a i)) ∧ ∀ i j, a i = a j → M.C i j = 0 := by
  let C := Ladder.matrix a F
  have h₁ (i : ℕ) : HasSum (fun j => (a j-a i)*C i j) d := by
    simpa only [C,Ladder.identity hf] using (hm i).1
  have h₂ (i : ℕ) : HasSum (fun j => (a j-a i)^2*C i j) (4*a i) := by
    have hh := (hm i).centered (a i)
    rw [show (d+4)*a i-d*a i=4*a i by ring] at hh
    simp only [C,pow_two,mul_assoc,Ladder.identity hf]
    exact hh
  refine ⟨⟨C,Ladder.positive hf,Ladder.symmetric a F,h₁,fun i => ⟨_,h₂ i,le_rfl⟩⟩,rfl,h₂,?_⟩
  intro i j he
  change Ladder.matrix a F i j = 0
  rw [Ladder.matrix,he,sub_self,div_zero]

theorem converse (hd : 0 < d) (h : Spectrum a) (hs : Scan d a) : Full d a := by
  obtain ⟨M,_,hm⟩ := realize_matrix (h.upward hd hs) (h.row hd hs)
  exact ⟨M,hm⟩

theorem equivalence (hd : 0 < d) (h : Spectrum a) :
    (Scan d a ↔ Nonempty (Data d a)) ∧ (Scan d a ↔ Full d a) := by
  have hf : Full d a → Nonempty (Data d a) := fun H => ⟨H.choose⟩
  have hs : Nonempty (Data d a) → Scan d a := fun H => H.some.scan h.2.1
  exact ⟨⟨fun H => hf (converse hd h H),hs⟩,⟨converse hd h,fun H => hs (hf H)⟩⟩

end FlatContainers.Riesz.Reconstruction
#print axioms FlatContainers.Riesz.Reconstruction.Data.scan
#print axioms FlatContainers.Riesz.Reconstruction.converse
#print axioms FlatContainers.Riesz.Reconstruction.equivalence
end

