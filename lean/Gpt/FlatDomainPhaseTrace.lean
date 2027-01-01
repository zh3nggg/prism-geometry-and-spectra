import Gpt.FlatDomainPhaseMeter

/-!
The variational trace bound for an arbitrary finite Bessel family.
No completeness of an infinite family is assumed. The residual is
estimated using the next variational price of a finite flag.
-/
noncomputable section
namespace FlatContainers.Phase
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {T : Form X Y} {n : ℕ}

def mode (b : T.Flag n) (i : Fin n) : T.domain := b.B (EuclideanSpace.single i 1)

lemma mode_norm (b : T.Flag n) (i : Fin n) : ‖mode b i‖ = 1 := by
  rw [mode,b.ortho]
  simp

lemma mode_on (b : T.Flag n) : Orthonormal ℂ (fun i => (mode b i).val) := by
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪b.basis (EuclideanSpace.single i 1),b.basis (EuclideanSpace.single j 1)⟫_ℂ = _
  rw [b.basis.inner_map_map]
  exact orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜:=ℂ) (ι:=Fin n)) i j

lemma price (b : T.Flag n) (x : Coeff n) :
    ‖T.gradient (b.B x)‖^2 = ∑ i : Fin n, T.level (i.val+1) * ‖x i‖^2 := by
  rw [b.energy,PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (⟪(T.level (i.val+1):ℂ) • x i,x i⟫_ℂ).re = _
  rw [inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  change T.level (i.val+1)*RCLike.re ⟪x i,x i⟫_ℂ = _
  rw [inner_self_eq_norm_sq]

lemma mode_price (b : T.Flag n) (i : Fin n) :
    ‖T.gradient (mode b i)‖^2 = T.level (i.val+1) := by
  rw [mode,price,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

def Bessel {ι : Type*} [Fintype ι] (u : ι → X) (q : ℝ) :=
  ∀ v : X, ∑ i, ‖⟪u i,v⟫_ℂ‖^2 ≤ q*‖v‖^2

variable [CompleteSpace X]

lemma probe_inner (b : T.Flag n) (v : T.domain) (x : Coeff n) :
    ⟪b.B x,v⟫_ℂ = ⟪x,b.probe v⟫_ℂ := by
  change ⟪b.basis.toContinuousLinearMap x,v.val⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma probe_mode (b : T.Flag n) (u : T.domain) (i : Fin n) :
    b.probe u i = ⟪(mode b i).val,u.val⟫_ℂ := by
  change _ = ⟪b.B (EuclideanSpace.single i 1),u⟫_ℂ
  rw [probe_inner,EuclideanSpace.inner_single_left,map_one,one_mul]

lemma probe_left (b : T.Flag n) (x : Coeff n) : b.probe (b.B x) = x := by
  refine ext_inner_left ℂ fun y => ?_
  rw [← probe_inner]
  exact b.basis.inner_map_map _ _

lemma projection {E v : ℝ} (h : T.CompactGraph) (hv : 0 < v)
    (b : T.Flag ((meter h hv).n E)) (hb : b.lower) (u : T.domain) :
    E*‖u‖^2-v*‖T.gradient u‖^2 ≤
      ∑ i : Fin ((meter h hv).n E), (E-v*T.level (i.val+1))*‖b.probe u i‖^2 := by
  let k := (meter h hv).n E
  let x := b.probe u
  let w := u-b.B x
  have hw : b.probe w = 0 := by rw [show w = u-b.B x from rfl,map_sub,probe_left,sub_self]
  have ho : ⟪b.B x,w⟫_ℂ = 0 := by rw [probe_inner,hw,inner_zero_right]
  have hg : ⟪T.gradient (b.B x),T.gradient w⟫_ℂ = 0 := by
    rw [b.weak,probe_inner,hw,inner_zero_right]
  have h₀ : b.B x + w = u := add_sub_cancel _ _
  have hn := norm_add_sq (𝕜:=ℂ) (b.B x) w
  rw [h₀,ho,b.ortho,map_zero,mul_zero,add_zero] at hn
  have he := norm_add_sq (𝕜:=ℂ) (T.gradient (b.B x)) (T.gradient w)
  rw [← map_add,h₀,hg,price,map_zero,mul_zero,add_zero] at he
  have hp : E*‖w‖^2 ≤ v*‖T.gradient w‖^2 := by
    have hh : E ≤ v*T.level (k+1) := ((meter h hv).edge E).le
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖w‖),
      mul_le_mul_of_nonneg_left (b.excludes h hb hw) hv.le]
  rw [hn,he,EuclideanSpace.norm_sq_eq]
  simp_rw [sub_mul,mul_assoc]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change E*((∑ i, ‖x i‖^2)+‖w‖^2) -
    v*((∑ i : Fin k, T.level (i.val+1)*‖x i‖^2)+‖T.gradient w‖^2) ≤
    E*(∑ i, ‖x i‖^2) - v*(∑ i : Fin k, T.level (i.val+1)*‖x i‖^2)
  linarith only [hp]

variable [CompleteSpace Y]

theorem trace_bound {ι : Type*} [Fintype ι] {q v : ℝ} (h : T.CompactGraph)
    (hv : 0 < v) (E : ℝ) (u : ι → T.domain) (hu : Bessel (fun i => (u i).val) q) :
    (∑ i, (E*‖u i‖^2-v*‖T.gradient (u i)‖^2)) ≤ q*(meter h hv).mean E := by
  let k := (meter h hv).n E
  obtain ⟨b,hb⟩ := h.resolved k
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => projection h hv b hb (u i))).trans ?_
  rw [Finset.sum_comm,Ladder.mean,Ladder.bill_sum,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,mul_comm q]
  refine mul_le_mul_of_nonneg_left ?_ ((meter h hv).gap_mem i.isLt).1
  have hh := hu (mode b i).val
  have hn : ‖(mode b i).val‖ = 1 := mode_norm _ _
  rw [hn,one_pow,mul_one] at hh
  simp_rw [probe_mode]
  exact (Finset.sum_congr rfl (fun j _ => congrArg (· ^ 2)
    (norm_inner_symm (𝕜:=ℂ) (mode b i).val (u j).val))).le.trans hh

end FlatContainers.Phase

