import Gpt.FlatDomainOddMatrix

/-!
Ground-state tests. The coordinate multipliers can be chosen to
commute even after truncation. Centering makes the two test waves
orthogonal to the ground mode while preserving their shifted
energies. No real-valued basis or simple eigenvalue is assumed.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Expansion.Pull
open Real MeasureTheory Set Filter Variational Sob Position
open scoped ENNReal Pointwise Topology InnerProductSpace ComplexConjugate ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {k l : Fin 2} {i j : ℕ} (hu : Body U)

lemma ground_gap (v : Domain U) (hv : ⟪wave hu 0,v.val⟫_ℂ = 0) :
    eigen U 2 * ‖v.val‖^2 ≤ ‖G U v‖^2 := by
  let s := tower hu 1
  obtain ⟨a,ha⟩ := finite_trials volume axes hu.opens hu.inhabited (1+1)
  obtain ⟨w,hw,hw1,_⟩ := s.val.hit ha
  have hn : ∃ v ∈ s.val.B.rangeᗮ, v ≠ 0 := ⟨w,hw,by intro h; simp [h] at hw1⟩
  let : FiniteDimensional ℂ s.val.B.range := LinearMap.finiteDimensional_range s.val.B
  obtain ⟨u,hp,h1,hm,_⟩ := next_mode (compactness U hu) s.val.B.range hn s.val.invariant
  have he := s.val.price hu s.property hp h1 hm
  change ‖G U u‖^2 = eigen U 2 at he
  rw [← he]
  exact hm v (complement hu v (n := 1) (fun i hi => by rw [show i=0 by omega]; exact hv))

lemma scalar_position (hU : Bornology.IsBounded U) (k : Fin 2) :
    ∃ (p : Position U k) (f : Point → ℝ), ∀ v : H, ∀ᵐ z ∂volume,
      p.X v z = f z • v z := by
  obtain ⟨f,hf,hc,he⟩ := cart_exists hU k
  obtain ⟨s⟩ := smooth_scheme U hf hc
  refine ⟨⟨s.bounded.mul ℂ,s.restrict ℂ,s.bounded.self,fun _ => rfl,?_⟩,f,?_⟩
  · intro v l
    rw [G,s.product]
    congr 1
    apply Lp.ext
    filter_upwards [(s.bounded_D l).act v.val,Sob.support v.property] with x hx hv
    rw [hx]
    by_cases hy : x ∈ U
    · rw [he x hy l]
      split <;> simp
    · split <;> simp [hv hy]
  · intro v
    exact s.bounded.act v

lemma pair (hU : Bornology.IsBounded U) :
    ∃ (p : Position U 0) (q : Position U 1), ∀ v, p.X (q.X v) = q.X (p.X v) := by
  obtain ⟨p,f,hp⟩ := scalar_position hU 0
  obtain ⟨q,g,hq⟩ := scalar_position hU 1
  refine ⟨p,q,fun v => ?_⟩
  apply Lp.ext
  filter_upwards [hp (q.X v),hq (p.X v),hp v,hq v] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,smul_comm]

def center (v : Domain U) := v - ⟪wave hu 0,v.val⟫_ℂ • vector hu 0

def test (p : Position U k) := center hu (p.T (vector hu 0))

lemma orth_test (p : Position U k) : ⟪wave hu 0,(test hu p).val⟫_ℂ = 0 := by
  simpa [test,center,rest,proj] using
    (rest_orth hu (p.T (vector hu 0)) (j := 0) (s := {0}) (by simp))

lemma coeff (z : ℂ) (v : Domain U) : (z • v).val = z • v.val := rfl

lemma entry_test (p : Position U k) : ⟪wave hu 1,(test hu p).val⟫_ℂ = p.entry hu 0 1 := by
  have h : ⟪wave hu 1,(vector hu 0).val⟫_ℂ = 0 :=
    (orthonormal hu).2 (show 1 ≠ (0:ℕ) by decide)
  rw [test,center,Submodule.coe_sub,coeff,inner_sub_right,
    inner_smul_right,h,mul_zero,sub_zero,p.lift]
  rfl

lemma modes_right (v : Domain U) :
    ⟪G U v,G U (vector hu 0)⟫_ℂ = (eigen U 1:ℂ)*⟪v.val,(vector hu 0).val⟫_ℂ := by
  rw [← inner_conj_symm,modes hu 0,map_mul,Complex.conj_ofReal,inner_conj_symm]

lemma centered (u v : Domain U) :
    ⟪G U (center hu u),G U (center hu v)⟫_ℂ -
      (eigen U 1:ℂ)*⟪(center hu u).val,(center hu v).val⟫_ℂ =
    ⟪G U u,G U v⟫_ℂ - (eigen U 1:ℂ)*⟪u.val,v.val⟫_ℂ := by
  simp only [center,map_sub,map_smul,Submodule.coe_sub,coeff,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,modes_right hu]
  rw [modes hu 0 v]
  ring

lemma mixed (p : Position U k) (v : Domain U) (h : l ≠ k) :
    (⟪source l v,p.X v.val⟫_ℂ).re = 0 := by
  have hh : ⟪v.val,G U (p.T v) l⟫_ℂ = -⟪G U v l,(p.T v).val⟫_ℂ := skew v (p.T v) l
  rw [p.product,ite_eq_right h,add_zero,← p.self,p.lift,
    ← inner_conj_symm (p.X v.val) (G U v l)] at hh
  have he := congrArg Complex.re hh
  simp only [Complex.neg_re,Complex.conj_re] at he
  rw [source,inner_smul_left]
  norm_num [Complex.mul_re]
  linarith

lemma pair_shift (p : Position U k) (q : Position U l) :
    ⟪G U (test hu p),G U (test hu q)⟫_ℂ -
      (eigen U 1:ℂ)*⟪(test hu p).val,(test hu q).val⟫_ℂ =
    ⟪p.X (vector hu 0).val,source l (vector hu 0)⟫_ℂ := by
  have h := q.correction (p.T (vector hu 0)) (vector hu 0)
  rw [modes_right hu,q.lift,q.self] at h
  rw [test,test,centered,p.lift,q.lift]
  rw [p.lift] at h
  exact h

lemma own (p : Position U k) :
    ‖G U (test hu p)‖^2 = eigen U 1*‖(test hu p).val‖^2 + 1 := by
  have h := congrArg Complex.re (pair_shift hu p p)
  have hG : (⟪G U (test hu p),G U (test hu p)⟫_ℂ).re = ‖G U (test hu p)‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (G U (test hu p))
  have hL : (⟪(test hu p).val,(test hu p).val⟫_ℂ).re = ‖(test hu p).val‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (test hu p).val
  rw [Complex.sub_re,hG,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hL,← inner_conj_symm (p.X _),Complex.conj_re,p.diagonal] at h
  have h₁ : ‖(vector hu 0).val‖ = 1 := unit hu 0
  linarith only [h,congrArg (fun x : ℝ => x^2) h₁]

lemma cross (p : Position U 0) (q : Position U 1) :
    (⟪G U (test hu p),G U (test hu q)⟫_ℂ).re =
      eigen U 1*(⟪(test hu p).val,(test hu q).val⟫_ℂ).re := by
  have h := congrArg Complex.re (pair_shift hu p q)
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ← inner_conj_symm (p.X _),Complex.conj_re,mixed p _ (by decide : (1:Fin 2) ≠ 0)] at h
  exact sub_eq_zero.mp h

end FlatContainers.Plane.Dirichlet.Expansion.Pull
end


/-!
For a simple or multiple ground level the real covariance of the
commuting coordinates allows conjugate coefficient pairs to be
tested with equal masses. Their summed costs have no mixed term.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Expansion.Pull
open Real MeasureTheory Set Filter Variational Sob Position
open scoped ENNReal Pointwise Topology InnerProductSpace ComplexConjugate ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {k l : Fin 2} {i j : ℕ} (hu : Body U)

lemma center_pair (u v : Domain U) :
    ⟪(center hu u).val,(center hu v).val⟫_ℂ =
    ⟪u.val,v.val⟫_ℂ - conj ⟪wave hu 0,u.val⟫_ℂ*⟪wave hu 0,v.val⟫_ℂ := by
  have he : ⟪(vector hu 0).val,(center hu v).val⟫_ℂ = 0 := by
    change ⟪wave hu 0,(center hu v).val⟫_ℂ = 0
    simpa [center,rest,proj] using (rest_orth hu v (j := 0) (s := {0}) (by simp))
  rw [show center hu u = u - ⟪wave hu 0,u.val⟫_ℂ • vector hu 0 by rfl,
    Submodule.coe_sub,coeff,inner_sub_left,inner_smul_left,he,mul_zero,sub_zero]
  rw [center,Submodule.coe_sub,coeff,inner_sub_right,inner_smul_right,
    ← inner_conj_symm u.val (vector hu 0).val,mul_comm]
  rfl

lemma self_real (p : Position U k) (v : H) :
    conj ⟪v,p.X v⟫_ℂ = ⟪v,p.X v⟫_ℂ := by
  rw [inner_conj_symm,p.self]

lemma real_pair (p : Position U 0) (q : Position U 1)
    (hc : ∀ v, p.X (q.X v) = q.X (p.X v)) :
    (⟪(test hu p).val,(test hu q).val⟫_ℂ).im = 0 := by
  have h : ⟪(test hu p).val,(test hu q).val⟫_ℂ =
      ⟪(test hu q).val,(test hu p).val⟫_ℂ := by
    rw [test,test,center_pair,center_pair,p.lift,q.lift]
    change ⟪p.X (wave hu 0),q.X (wave hu 0)⟫_ℂ -
      conj ⟪wave hu 0,p.X (wave hu 0)⟫_ℂ * ⟪wave hu 0,q.X (wave hu 0)⟫_ℂ =
      ⟪q.X (wave hu 0),p.X (wave hu 0)⟫_ℂ -
      conj ⟪wave hu 0,q.X (wave hu 0)⟫_ℂ * ⟪wave hu 0,p.X (wave hu 0)⟫_ℂ
    rw [self_real p,self_real q,p.self,q.self,hc,mul_comm]
  have hi := congrArg Complex.im h
  rw [← inner_conj_symm (test hu q).val (test hu p).val,Complex.conj_im] at hi
  linarith only [hi]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma mix (x y : E) (a b : ℂ) :
    ‖a • x + b • y‖^2 = ‖a‖^2*‖x‖^2 + ‖b‖^2*‖y‖^2 +
      2*((conj a*b)*⟪x,y⟫_ℂ).re := by
  rw [norm_add_sq (𝕜 := ℂ),norm_smul,norm_smul,mul_pow,mul_pow,inner_smul_left,
    inner_smul_right,mul_assoc,add_right_comm]
  rfl

lemma both (x y : E) (a b : ℂ) :
    ‖a • x+b • y‖^2 + ‖conj a • x+conj b • y‖^2 =
      2*(‖a‖^2*‖x‖^2 + ‖b‖^2*‖y‖^2 + 2*(conj a*b).re*(⟪x,y⟫_ℂ).re) := by
  rw [mix,mix,RCLike.norm_conj,RCLike.norm_conj,← map_mul]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

lemma same (x y : E) (a b : ℂ) (h : (⟪x,y⟫_ℂ).im = 0) :
    ‖conj a • x+conj b • y‖^2 = ‖a • x+b • y‖^2 := by
  rw [mix,mix,RCLike.norm_conj,RCLike.norm_conj]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,h,mul_zero]
  ring

end

lemma cost (p : Position U 0) (q : Position U 1)
    (hc : ∀ v, p.X (q.X v) = q.X (p.X v)) (a b : ℂ) :
    (eigen U 2-eigen U 1)*‖a • (test hu p).val+b • (test hu q).val‖^2 ≤
      ‖a‖^2+‖b‖^2 := by
  let X := test hu p
  let Y := test hu q
  have h (s t : ℂ) : eigen U 2*‖s • X.val+t • Y.val‖^2 ≤
      ‖s • G U X+t • G U Y‖^2 := by
    have hh : ⟪wave hu 0,(s • X+t • Y).val⟫_ℂ = 0 := by
      rw [Submodule.coe_add,coeff,coeff,inner_add_right,inner_smul_right,inner_smul_right]
      simp only [X,Y,orth_test,mul_zero,add_zero]
    have h₀ := ground_gap hu _ hh
    rwa [map_add,map_smul,map_smul] at h₀
  have h₁ := add_le_add (h a b) (h (conj a) (conj b))
  rw [← mul_add,both,both,own hu p,own hu q,cross hu p q] at h₁
  have h₂ := both X.val Y.val a b
  rw [same _ _ _ _ (real_pair hu p q hc)] at h₂
  unfold X Y at h₁ h₂
  linarith only [h₁,congrArg (fun t => eigen U 2*t) h₂,congrArg (fun t => eigen U 1*t) h₂]

theorem overlap (p : Position U 0) (q : Position U 1)
    (hc : ∀ v, p.X (q.X v) = q.X (p.X v)) :
    (eigen U 2-eigen U 1)*(p.square hu 0 1 + q.square hu 0 1) ≤ 1 := by
  let a := p.entry hu 0 1
  let b := q.entry hu 0 1
  let f := conj a • (test hu p).val + conj b • (test hu q).val
  have h : ⟪wave hu 1,f⟫_ℂ = ((‖a‖^2+‖b‖^2:ℝ):ℂ) := by
    unfold f
    rw [inner_add_right,inner_smul_right,inner_smul_right,entry_test,entry_test]
    change conj a*a + conj b*b = _
    rw [mul_comm (conj a),mul_comm (conj b),Complex.mul_conj',Complex.mul_conj']
    push_cast
    rfl
  have hn := norm_inner_le_norm (𝕜 := ℂ) (wave hu 1) f
  rw [h,unit hu,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hn
  have h₁ := cost hu p q hc (conj a) (conj b)
  rw [RCLike.norm_conj,RCLike.norm_conj] at h₁
  have hp := sub_nonneg.mpr (ordered hu (show 1 ≤ 2 by decide))
  have hs : 0 ≤ ‖a‖^2+‖b‖^2 := by positivity
  change (eigen U 2-eigen U 1)*(‖a‖^2+‖b‖^2) ≤ 1
  rcases hs.eq_or_lt with he|he
  · rw [← he,mul_zero]
    norm_num
  apply le_of_mul_le_mul_right _ he
  change (eigen U 2-eigen U 1)*‖f‖^2 ≤ _ at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hn 2) hp]

end FlatContainers.Plane.Dirichlet.Expansion.Pull
#print axioms FlatContainers.Plane.Dirichlet.Expansion.Pull.overlap
end


/-!
The second entry has a unit upper bound in the ground-state
first moment. All subsequent positive terms charge at least the
third level gap. This proves the planar sum bound for all open
sets of finite area by exhaustion.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet.Expansion.Pull
open Real MeasureTheory Set Filter Variational Sob Position
open scoped ENNReal Pointwise Topology InnerProductSpace ComplexConjugate ContDiff

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U : Region} {k l : Fin 2} {i j : ℕ} (hu : Body U)

open Riesz.Ladder

lemma finite_sum {s t a b : ℝ} {w c : ℕ → ℝ}
    (h₁ : HasSum (fun j => w j*c j) 2)
    (h₂ : HasSum (fun j => w j^2*c j) b)
    (h₀ : w 0 = 0) (h₀' : w 1 = s) (h₃ : s ≤ t)
    (h₄ : s*c 1 ≤ 1) (h₅ : ∀ j, 2 ≤ j → t ≤ w j)
    (hc : ∀ j, 0 ≤ c j) (ht : 0 ≤ t) (ha : b ≤ a) :
    s+t ≤ a := by
  have h₆ := (Moment.point (fun _ => 0) 0 1 (t-s)).1
  have he : t*2 ≤ b+(t-s) := by
    refine hasSum_le ?_ (h₁.mul_left t) (h₂.add h₆)
    intro j
    by_cases hj : j = 0
    · simp [hj,h₀,atom]
    by_cases hj' : j = 1
    · simp only [hj',h₀',atom,ite_true]
      linarith only [mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr h₃)]
    simp only [atom,ite_eq_right hj',add_zero]
    have hw := h₅ j (by omega)
    linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg (ht.trans hw) (hc j))]
  linarith only [he,ha]

include hu in
theorem bounded (hU : Bornology.IsBounded U) :
    eigen U 2 + eigen U 3 ≤ 6*eigen U 1 := by
  obtain ⟨p,q,hc⟩ := pair hU
  obtain ⟨a,ha,ha'⟩ := p.second_sum hu 0
  obtain ⟨b,hb,hb'⟩ := q.second_sum hu 0
  have h : eigen U 2-eigen U 1 + (eigen U 3-eigen U 1) ≤ 4*eigen U 1 := by
    refine finite_sum (b := a+b) (w := fun j => eigen U (j+1)-eigen U 1)
      (c := fun j => p.square hu 0 j + q.square hu 0 j)
      ?_ ?_ (sub_self _) rfl (sub_le_sub (ordered hu (by decide : 2 ≤ 3)) le_rfl)
      (overlap hu p q hc) ?_ (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sub_nonneg.mpr (ordered hu (by decide : 1 ≤ 3))) ?_
    · simpa only [mul_add,one_add_one_eq_two] using (p.first_sum hu 0).add (q.first_sum hu 0)
    · simpa only [mul_add] using ha.add hb
    · intro j hj
      exact sub_le_sub (ordered hu (by omega : 3 ≤ j+1)) le_rfl
    · change a+b ≤ 4*eigen U (0+1)
      rw [← energy hu 0,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,mul_add]
      exact add_le_add ha' hb'
  linarith only [h]

include hu in
theorem ashbaugh_benguria :
    eigen U 2 + eigen U 3 ≤ 6*eigen U 1 := by
  obtain ⟨c,hc⟩ := hu.inhabited
  apply le_of_tendsto_of_tendsto' ((exhaustion hu 2 c hc).add (exhaustion hu 3 c hc))
    ((exhaustion hu 1 c hc).const_mul 6)
  intro m
  have hv : Body (U ∩ Metric.ball c ((m:ℝ)+1)) :=
    ⟨hu.toRegular.subset inter_subset_left (hu.opens.inter Metric.isOpen_ball),
      ⟨c,hc,Metric.mem_ball_self (by positivity)⟩⟩
  exact bounded hv (Metric.isBounded_ball.subset inter_subset_right)

end FlatContainers.Plane.Dirichlet.Expansion.Pull
#print axioms FlatContainers.Plane.Dirichlet.Expansion.Pull.ashbaugh_benguria
end

