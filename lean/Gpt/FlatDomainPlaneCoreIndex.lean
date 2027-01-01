import Gpt.FlatDomainForm
import Gpt.FlatDomainSobBarrier

/-!
Scalar extension for a pair of forms. The real subspace is specified by
its splitting and the two norm identities. A complex linear constraint
on a trial space then tests both real components independently.
-/
noncomputable section
namespace FlatContainers.PlaneCore
open Variational Sob
open scoped InnerProductSpace

variable {H K A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [AddCommGroup A] [Module ℝ A]
    {T : Form H K} {j n : ℕ} {a b : ℝ}

structure RealPart (T : Form H K) (A : Type*) [AddCommGroup A] [Module ℝ A] where
  view : A →ₗ[ℝ] T.domain
  inj : Function.Injective view
  split : ∀ u, ∃ f g, u = view f + Complex.I • view g
  mass : ∀ f g, ‖view f + Complex.I • view g‖^2 = ‖view f‖^2 + ‖view g‖^2
  cost : ∀ f g, ‖T.gradient (view f + Complex.I • view g)‖^2 =
    ‖T.gradient (view f)‖^2 + ‖T.gradient (view g)‖^2

namespace RealPart

def excess (T : Form H K) (b : ℝ) (u : T.domain) : ℝ :=
  ‖T.gradient u‖^2 - b*‖u‖^2

def probe (T : Form H K) (b : ℝ) (u : T.domain) : T.domain →ₗ[ℂ] ℂ where
  toFun v := ⟪T.gradient u,T.gradient v⟫_ℂ - (b:ℂ)*⟪u,v⟫_ℂ
  map_add' v w := by simp only [map_add,inner_add_right]; ring
  map_smul' c v := by simp only [map_smul,inner_smul_right,RingHom.id_apply,smul_eq_mul]; ring

lemma im_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (u v : X)
    (h : ‖u + Complex.I • v‖^2 = ‖u‖^2 + ‖v‖^2) : (⟪u,v⟫_ℂ).im = 0 := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,norm_smul,Complex.norm_I,one_mul] at h
  change ‖u‖^2 + 2*(Complex.I*⟪u,v⟫_ℂ).re + ‖v‖^2 = _ at h
  rw [Complex.I_mul_re] at h
  linarith

variable (R : RealPart T A)

lemma probe_real (f g : A) (b : ℝ) :
    (probe T b (R.view f) (R.view g)).im = 0 := by
  have hc := R.cost f g
  rw [map_add,map_smul] at hc
  change (⟪T.gradient (R.view f),T.gradient (R.view g)⟫_ℂ -
    (b:ℂ)*⟪R.view f,R.view g⟫_ℂ).im = 0
  rw [Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,im_zero _ _ hc,im_zero _ _ (R.mass f g)]
  ring

lemma split_zero {x f g : A}
    (h : probe T b (R.view x) (R.view f + Complex.I • R.view g) = 0) :
    probe T b (R.view x) (R.view f) = 0 ∧ probe T b (R.view x) (R.view g) = 0 := by
  rw [map_add,map_smul,smul_eq_mul] at h
  have h₀ := congrArg Complex.re h
  have h₁ := congrArg Complex.im h
  rw [Complex.add_re,Complex.I_mul_re,R.probe_real,neg_zero,add_zero,Complex.zero_re] at h₀
  rw [Complex.add_im,Complex.I_mul_im,R.probe_real,zero_add,Complex.zero_im] at h₁
  exact ⟨Complex.ext h₀ (R.probe_real _ _ b),Complex.ext h₁ (R.probe_real _ _ b)⟩

lemma split_excess (f g : A) (b : ℝ) :
    excess T b (R.view f + Complex.I • R.view g) =
      excess T b (R.view f) + excess T b (R.view g) := by
  unfold excess
  rw [R.mass,R.cost]
  ring

lemma perp {u v : T.domain} (h : probe T b u v = 0) (t : ℝ) :
    excess T b (u + t • v) = excess T b u + t^2*excess T b v := by
  change ⟪T.gradient u,T.gradient v⟫_ℂ - (b:ℂ)*⟪u,v⟫_ℂ = 0 at h
  unfold excess
  rw [← Complex.coe_smul, map_add,map_smul,norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),
    inner_smul_right,inner_smul_right,sub_eq_zero.mp h,norm_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
  simp only [RCLike.re_to_complex,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma basis_probe (W : (Fin n → ℝ) →ₗ[ℝ] T.domain) (u : T.domain)
    (h : ∀ i, probe T b (W (Pi.basisFun ℝ (Fin n) i)) u = 0)
    (x : Fin n → ℝ) : probe T b (W x) u = 0 := by
  let e := Pi.basisFun ℝ (Fin n)
  change ⟪T.gradient (W x),T.gradient u⟫_ℂ - (b:ℂ)*⟪W x,u⟫_ℂ = 0
  rw [← e.sum_repr x,map_sum,map_sum,sum_inner,sum_inner,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,← Complex.coe_smul,map_smul,inner_smul_left,inner_smul_left]
  have hi : ⟪T.gradient (W (e i)),T.gradient u⟫_ℂ - (b:ℂ)*⟪W (e i),u⟫_ℂ = 0 := h i
  rw [sub_eq_zero.mp hi]
  ring

lemma one_more (ha : a ∈ T.admissible j) (hab : a < b) (hn : n < j)
    (W : (Fin n → ℝ) →ₗ[ℝ] A) :
    ∃ z, excess T b (R.view z) < 0 ∧ ∀ x, probe T b (R.view (W x)) (R.view z) = 0 := by
  obtain ⟨_,B,hB,hc⟩ := ha
  let P := LinearMap.pi (fun i => probe T b ((R.view.comp W) (Pi.basisFun ℝ (Fin n) i)))
  obtain ⟨t,ht,ht'⟩ := Direct.kernel_unit B hB P (by simpa [Coeff] using hn)
  have he : excess T b (B t) < 0 := by
    have hh := hc t
    rw [ht',one_pow,mul_one] at hh
    rw [excess,ht',one_pow,mul_one]
    exact sub_neg.mpr (hh.trans_lt hab)
  obtain ⟨f,g,hg⟩ := R.split (B t)
  have ho (x) := basis_probe (b:=b) (R.view.comp W) (B t) (fun i => congrFun ht i) x
  rw [hg,R.split_excess] at he
  by_cases hf : excess T b (R.view f) < 0
  · exact ⟨f,hf,fun x => (R.split_zero (x:=W x) (hg ▸ ho x)).1⟩
  · exact ⟨g,by linarith,fun x => (R.split_zero (x:=W x) (hg ▸ ho x)).2⟩

lemma zero (T : Form H K) (b : ℝ) : excess T b 0 = 0 := by simp [excess]

lemma extract (ha : a ∈ T.admissible j) (hab : a < b) (hn : n ≤ j) :
    ∃ W : (Fin n → ℝ) →ₗ[ℝ] A, ∀ x, x ≠ 0 → excess T b (R.view (W x)) < 0 := by
  induction n with
  | zero =>
    exact ⟨0,fun x hx => False.elim (hx (Subsingleton.elim _ _))⟩
  | succ n ih =>
    obtain ⟨W,hw⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨z,hz,ho⟩ := R.one_more ha hab hn W
    let B : (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) × ℝ :=
      LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
    let V := W.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight z)
    refine ⟨V.comp B.toLinearMap,fun x hx => ?_⟩
    change excess T b (R.view (W (B x).1 + (B x).2 • z)) < 0
    rw [map_add,map_smul,perp (ho _)]
    by_cases h : (B x).1 = 0
    · have h' : (B x).2 ≠ 0 := by
        intro he
        exact hx (B.injective (by rw [map_zero]; exact Prod.ext h he))
      rw [h,map_zero,map_zero,zero,zero_add]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h') hz
    · exact add_neg_of_neg_of_nonpos (hw _ h) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz.le)

end RealPart
end FlatContainers.PlaneCore

