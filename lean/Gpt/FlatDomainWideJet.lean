import Gpt.FlatDomainPhaseOrders

/-!
For each prefix the modulated trace has a common supporting parabola
through the value at any fixed phase. This gives a two-sided estimate
after averaging over the circle, without a common minimizing phase.
-/
noncomputable section
namespace FlatContainers.Phase.Wide
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll Gauge
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {v E t s : ℝ} {a b : UnitPhase} {k n : ℕ}

lemma exact_bill (L : Ladder) (k : ℕ) : L.mean (L.z k) = L.bill (L.z k) k := by
  rw [Ladder.mean,Ladder.bill_sum,Ladder.bill_sum]
  have hk : k < L.n (L.z k) := L.lt_n.mpr le_rfl
  symm
  apply Finset.sum_subset (Finset.range_mono hk.le)
  intro i hi hn
  have hh : k ≤ i := le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
  exact sub_eq_zero.mpr (le_antisymm (L.ordered hh) (L.lt_n.mp (Finset.mem_range.mp hi)))

lemma minimum (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase)
    (u : Fin k → (c.phaseTwist a).space U)
    (hu : Orthonormal ℂ (fun i => (u i).val)) :
    (lane ho hv a).pre k ≤ ∑ i, v*‖(c.phaseTwist a).grad U (u i)‖^2 := by
  let L := lane ho hv a
  have hb : Bessel (fun i => (u i).val) 1 :=
    fun w => by rw [one_mul]; exact hu.sum_inner_products_le (s:=Finset.univ) w
  have hh : (∑ i, (L.z k*‖u i‖^2-v*‖(c.phaseTwist a).grad U (u i)‖^2)) ≤
      1*L.mean (L.z k) :=
    trace_bound ((c.phaseTwist a).compact (c.phase_open ho a)) hv _ u hb
  have hn (i) : ‖u i‖ = 1 := hu.1 i
  simp only [hn,one_pow,mul_one,one_mul,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,exact_bill,Ladder.bill] at hh
  exact (sub_le_sub_iff_left _).mp hh

def current (p : State) := 2*(Complex.I*⟪p.2 0,p.1⟫_ℂ).re

lemma jet_price (t : ℝ) (p : State) :
    ‖(jet t p).2‖^2 = ‖p.2‖^2+t*current p+t^2*‖p.1‖^2 := by
  have ha : line t (axes 0) = (t:ℂ)*Complex.I := by simp [line,axes]
  have hb : line t (axes 1) = 0 := by simp [line,axes]
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Fin.sum_univ_two,
    jet_snd,jet_snd,isometry,isometry,ha,hb,zero_smul,add_zero,norm_add_sq (𝕜:=ℂ),
    inner_smul_right,norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]
  simp only [RCLike.re_to_complex,current,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

lemma moving (h : carrier t c.step * a.val = b.val) (u : (c.phaseTwist a).space U) :
    ‖(c.phaseTwist b).grad U (send h U u)‖^2 = ‖(c.phaseTwist a).grad U u‖^2 +
      t*current (u.val,(c.phaseTwist a).grad U u) + t^2*‖u‖^2 := by
  rw [(c.phaseTwist b).grad_eq (v:=send h U u) (closed h ((c.phaseTwist a).grad_mem u))]
  exact jet_price _ _


lemma carry_on (h : carrier t c.step * a.val = b.val) (w : Fin k → (c.phaseTwist a).space U)
    (hw : Orthonormal ℂ (fun i => (w i).val)) :
    Orthonormal ℂ (fun i => (send h U (w i)).val) := by
  let S : H →ₗᵢ[ℂ] H := ⟨(shift t).toLinearMap,isometry t⟩
  refine orthonormal_iff_ite.mpr (fun i j => ?_)
  exact (S.inner_map_map (w i).val (w j).val).trans (orthonormal_iff_ite.mp hw i j)

lemma ensemble (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (k : ℕ) :
    ∃ w : Fin k → (c.phaseTwist a).space U, Orthonormal ℂ (fun i => (w i).val) ∧
      ∀ i, v*‖(c.phaseTwist a).grad U (w i)‖^2 = (lane ho hv a).z i.val := by
  obtain ⟨F,_⟩ := ((c.phaseTwist a).compact (c.phase_open ho a)).resolved k
  exact ⟨mode F,mode_on F,fun i => congrArg (v*·) (mode_price F i)⟩

lemma trial (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (k : ℕ) :
    ∃ B : ℝ, ∀ {b : UnitPhase} {t : ℝ}, carrier t c.step * a.val = b.val →
      (lane ho hv b).pre k ≤ (lane ho hv a).pre k + t*B + k*v*t^2 := by
  obtain ⟨w,hw,hg⟩ := ensemble ho hv a k
  let p : Fin k → State := fun i => ((w i).val,(c.phaseTwist a).grad U (w i))
  refine ⟨∑ i, v*current (p i),?_⟩
  intro b t h
  refine (minimum ho hv b (fun i => send h U (w i)) (carry_on h w hw)).trans_eq ?_
  rw [Ladder.pre,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  have hc : k*v*t^2 = ∑ _ : Fin k, v*t^2 := by simp [mul_assoc]
  rw [hc,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn : ‖w i‖ = 1 := hw.1 i
  rw [moving,hn,← hg i]
  unfold p
  ring

end FlatContainers.Phase.Wide

