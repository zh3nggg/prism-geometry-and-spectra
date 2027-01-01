import Gpt.FlatDomainPhaseRead

/-!
Synthesis from one-cell waves and exact orthogonality of translates.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable (c : Deck)

def echo (a : UnitPhase) (q : ℕ) (u : ℕ → H) : H :=
  ∑ i ∈ Finset.range q, a.val^i • send c i (u i)

lemma echo_read (a : UnitPhase) (q : ℕ) (u : ℕ → H)
    (hu : ∀ i, clip 0 c.P (u i) = u i) {j : ℕ} (hj : j < q) :
    read c j (echo c a q u) = a.val^j • u j := by
  rw [echo,map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [map_smul,read_send c (hu j),ite_eq_left rfl]
  intro i _ h
  rw [map_smul,read_send c (hu i),ite_eq_right (Ne.symm h),smul_zero]

lemma echo_inner (a : UnitPhase) (q : ℕ) (u : ℕ → H)
    (hu : ∀ i, clip 0 c.P (u i) = u i) (v : H) :
    ⟪echo c a q u,v⟫_ℂ =
    ∑ i ∈ Finset.range q, conj (a.val^i) * ⟪u i,read c i v⟫_ℂ := by
  rw [echo,sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left,send_inner c i (hu i)]

lemma echo_norm (a : UnitPhase) (q : ℕ) (u : ℕ → H)
    (hu : ∀ i, clip 0 c.P (u i) = u i) :
    ‖echo c a q u‖^2 = ∑ i ∈ Finset.range q, ‖u i‖^2 := by
  have hh : ⟪echo c a q u,echo c a q u⟫_ℂ =
      ∑ i ∈ Finset.range q, ⟪u i,u i⟫_ℂ := by
    rw [echo_inner c a q u hu]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [echo_read c a q u hu (Finset.mem_range.mp hi),inner_smul_right,
      ← mul_assoc,self_conj_pow,one_mul]
  have hr := congrArg Complex.re hh
  simp only [Complex.re_sum] at hr
  simp only [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  exact hr

lemma fold_inner (a : UnitPhase) (q : ℕ) (u v : H) :
    ⟪fold c a q u,v⟫_ℂ = ⟪u,echo c a q (fun _ => clip 0 c.P v)⟫_ℂ := by
  rw [fold_eq,sum_inner,echo,inner_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [inner_smul_left,starRingEnd_self_apply,inner_smul_right,read_inner]

end FlatContainers.Phase.Cells

/-!
A compactly supported test on an opened q-fold cover becomes a test
for every phase under the finite Fourier transform. The extra translate
in witness supplies precisely the missing part of the second strip.
-/
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable (c : Deck)

def pull (i : ℕ) := tau (-(i*c.P))

def witness (a : UnitPhase) (q : ℕ) : H →L[ℂ] H :=
  (∑ i ∈ Finset.range q, conj (a.val^i) • pull c i) + a.val • tau c.P

lemma witness_eq (a : UnitPhase) (q : ℕ) (u : H) :
    witness c a q u =
      (∑ i ∈ Finset.range q, conj (a.val^i) • pull c i u) + a.val • tau c.P u := by
  simp [witness]

lemma read_succ (j : ℕ) (u : H) :
    clip c.P (c.P+c.P) (pull c j u) = tau c.P (read c (j+1) u) := by
  change _ = tau c.P (clip 0 c.P (tau (-((j+1:ℕ)*c.P)) u))
  rw [moved_clip,add_zero,tau_add,← cell_shift,
    show c.P + -(j*c.P+c.P) = -(j*c.P) by ring]
  rfl

lemma read_start (u : H) :
    clip c.P (c.P+c.P) (tau c.P u) = tau c.P (read c 0 u) := by
  change _ = tau c.P (clip 0 c.P (tau (-((0:ℕ)*c.P)) u))
  rw [Nat.cast_zero,zero_mul,neg_zero,tau_zero,moved_clip,add_zero]

lemma shift_sum (a : UnitPhase) (q : ℕ) (u : H) (hu : read c q u = 0) :
    (∑ i ∈ Finset.range q, conj (a.val^i) • read c (i+1) u) + a.val • read c 0 u =
      a.val • fold c a q u := by
  have he (j : ℕ) :
      a.val • conj (a.val^(j+1)) • read c (j+1) u =
        conj (a.val^j) • read c (j+1) u := by
    rw [smul_smul,pow_succ',map_mul,← mul_assoc,mul_comm _ (conj a.val),self_conj,one_mul]
  have hs := Finset.sum_range_succ' (fun i => a.val • conj (a.val^i) • read c i u) q
  rw [Finset.sum_range_succ,hu,smul_zero,smul_zero,add_zero,pow_zero,map_one,one_smul] at hs
  rw [fold_eq,Finset.smul_sum]
  simpa only [he] using hs.symm

lemma seam (a : UnitPhase) (q : ℕ) {u : H} (hu : clip 0 (q*c.P) u = u) :
    (c.phaseTwist a).tile (fold c a q u) =
      clip 0 (c.P+c.P) (witness c a q u) := by
  have hq : read c q u = 0 := by
    rw [read_cell,clip_void hu (Or.inl le_rfl),map_zero]
  have hn : clip 0 c.P (tau c.P u) = 0 := by
    have hh := moved_clip c.P 0 (q*c.P) u
    rw [hu,add_zero] at hh
    exact clip_void hh.symm (Or.inr le_rfl)
  have he : clip 0 c.P (witness c a q u) = fold c a q u := by
    rw [witness_eq,map_add,map_smul,hn,smul_zero,add_zero,map_sum,fold_eq]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [clip_join _ c.pos.le (by linarith [c.pos] : c.P ≤ c.P+c.P),he]
  change fold c a q u + a.val • tau c.P (fold c a q u) = _
  congr 1
  rw [witness_eq,map_add,map_smul,read_start,map_sum,← map_smul,← shift_sum c a q u hq,
    map_add,map_smul,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,read_succ]

def liftAt (p : State) : (H →L[ℂ] H) →ₗ[ℂ] State where
  toFun A := transfer A p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {U : Region} {q : ℕ}

lemma witness_test (a : UnitPhase) (hp : c.Periodic U) {p : State}
    (ht : p ∈ Sob.test ℂ volume axes (cut c q U)) :
    transfer (witness c a q) p ∈ Sob.test ℂ volume axes U := by
  change liftAt p (witness c a q) ∈ _
  rw [witness,map_add,map_sum,map_smul]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (translate_pair (-(i*c.P)) ht
      (fun z hz => (back_periodic c hp i z).mpr hz.1))
  exact Submodule.smul_mem _ _ (translate_pair c.P ht
    (fun z hz => (hp z).mpr hz.1))

lemma folded (a : UnitPhase) (hp : c.Periodic U) (hq : 0 < q) {p : State}
    (ht : p ∈ Sob.graph ℂ volume axes (cut c q U)) :
    transfer (fold c a q) p ∈ (c.phaseTwist a).closed U := by
  apply closure_minimal (s := (Sob.test ℂ volume axes (cut c q U) : Set State))
    (t := transfer (fold c a q) ⁻¹' ((c.phaseTwist a).closed U : Set State)) ?_
    (((c.phaseTwist a).tests U).isClosed_topologicalClosure.preimage
      (transfer (fold c a q)).continuous) ht
  intro x hx
  have hc := transfer_clip.mp (cut_inside c hp hq (Sob.test_le hx))
  apply (c.phaseTwist a).includes
  refine ⟨transfer_clip.mpr ⟨fold_inside c a q x.1,fun i => fold_inside c a q (x.2 i)⟩,
    _,witness_test c a hp hx,?_⟩
  exact Prod.ext (seam c a q hc.1) (PiLp.ext fun i => seam c a q (hc.2 i))

end FlatContainers.Phase.Cells
