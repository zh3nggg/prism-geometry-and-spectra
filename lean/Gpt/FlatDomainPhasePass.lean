import Gpt.FlatDomainPhasePlanar
import Gpt.FlatDomainPhaseForward

/-!
Finite comparisons for the opened strips. Two secants of the first
Riesz mean recover closed counts, with an error bounded independently
of q before division by q. No rank-discarding argument is needed.
-/
noncomputable section
namespace FlatContainers.Phase.Cells
open Real MeasureTheory Set Filter Variational Sob Plane Plane.Dirichlet Plane.Roll
open scoped ENNReal Pointwise Topology InnerProductSpace ContDiff ComplexConjugate

variable {c : Deck} {U : Region} {v E t s : ℝ}

def book (ho : c.Opened U) (hv : 0 < v) (n : ℕ) :=
  planar (cut_body c ho (q:=n+2) (Nat.succ_pos _)) hv

lemma mean_lane (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (E : ℝ) :
    (lane ho hv a).mean E ≤ (envelope ho hv).mean E := by
  let k := (lane ho hv a).n E
  refine le_trans ?_ ((envelope ho hv).best E k)
  exact sub_le_sub_left (Finset.sum_le_sum (s:=Finset.range k)
    (fun i _ => (lower_envelope ho hv).le a i)) _

lemma back (ho : c.Opened U) (hv : 0 < v) (E : ℝ) (n : ℕ) :
    (envelope ho hv).loss E ≤ debt (book ho hv n) (n+2) E := by
  have hh : (book ho hv n).mean E ≤ (n+2:ℕ)*(envelope ho hv).mean E := by
    refine le_trans (reverse ho hv one (q:=n+2) (Nat.succ_pos _) E) ?_
    have he := Finset.sum_le_sum (s:=Finset.univ)
      (fun i : Fin (n+2) => fun _ => mean_lane ho hv (Grid.phase one i) E)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    exact he
  exact sub_le_sub_left ((div_le_iff₀' (by positivity)).mpr hh) _

def adjusted (L : Ladder) (ρ E : ℝ) (k : ℕ) :=
  L.bill E k - √(ρ*k*L.pre k) - ρ*k

lemma mean_pair (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (E : ℝ) (k : ℕ) :
    2*adjusted (envelope ho hv) (ratio c v) E k ≤
      (lane ho hv a).mean E + (lane ho hv (other a)).mean E := by
  have h := add_le_add ((lane ho hv a).best E k) ((lane ho hv (other a)).best E k)
  unfold adjusted Ladder.bill at *
  linarith only [h,pair_prefix ho hv a k]

lemma sum_pair (ho : c.Opened U) (hv : 0 < v) (he : 0 ≤ E) (k n : ℕ) :
    (n+2:ℕ)*adjusted (envelope ho hv) (ratio c v) E k ≤
      (book ho hv n).mean E + allowance ho hv E := by
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun i : Fin (n+2) => fun _ => mean_pair ho hv (Grid.phase one i) E k)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib] at hh
  simp_rw [← Grid.phase_other] at hh
  change _ ≤ phaseSum ho hv one (n+2) E + phaseSum ho hv (other one) (n+2) E at hh
  have h₀ : phaseSum ho hv one (n+2) E - allowance ho hv E ≤
      (book ho hv n).mean E := forward ho hv he one n
  have h₁ : phaseSum ho hv (other one) (n+2) E - allowance ho hv E ≤
      (book ho hv n).mean E := forward ho hv he _ n
  linarith only [h₀,h₁,hh]

lemma ahead (ho : c.Opened U) (hv : 0 < v) (he : 0 ≤ E) (k n : ℕ) :
    debt (book ho hv n) (n+2) E ≤
      E^2/8-k*E+(envelope ho hv).pre k+√(ratio c v*k*(envelope ho hv).pre k)+ratio c v*k+
      allowance ho hv E/(n+2:ℕ) := by
  have hh := (le_div_iff₀' (by positivity : (0:ℝ) < (n+2:ℕ))).mpr (sum_pair ho hv he k n)
  rw [add_div,adjusted,Ladder.bill] at hh
  rw [debt]
  linarith only [hh]

lemma bottom_secant (ho : c.Opened U) (hv : 0 < v) (he : 0 ≤ E) (hs : E < s)
    (hs' : s < (envelope ho hv).z ((envelope ho hv).n E)) (n : ℕ) :
    (book ho hv n).n E/((n+2:ℕ):ℝ) ≤
      ((envelope ho hv).n E:ℝ) + (allowance ho hv E/(s-E))/(n+2:ℕ) := by
  have hi (i : Fin (n+2)) :
      (lane ho hv (Grid.phase one i)).mean s - (lane ho hv (Grid.phase one i)).mean E ≤
      (envelope ho hv).n E * (s-E) := by
    let L := lane ho hv (Grid.phase one i)
    have h₀ : L.n s ≤ (envelope ho hv).n E :=
      (count_lane ho hv _ s).trans ((envelope ho hv).n_le.mpr hs')
    have h₁ := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr h₀) (sub_nonneg.mpr hs.le)
    change L.mean s - L.mean E ≤ _
    linarith only [h₁,L.secant s E]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change phaseSum ho hv one (n+2) s - phaseSum ho hv one (n+2) E ≤ _ at hh
  have hm : (book ho hv n).mean s ≤ phaseSum ho hv one (n+2) s :=
    reverse ho hv one (Nat.succ_pos _) s
  have hb : phaseSum ho hv one (n+2) E - allowance ho hv E ≤
      (book ho hv n).mean E := forward ho hv he one n
  have hq : (0:ℝ) < (n+2:ℕ) := by positivity
  rw [div_le_iff₀' hq,mul_add,mul_div_cancel₀ _ hq.ne',← sub_le_iff_le_add',le_div_iff₀
    (sub_pos.mpr hs)]
  linarith only [hh,hm,hb,(book ho hv n).secant E s]

lemma rise_lane (ho : c.Opened U) (hv : 0 < v) (a : UnitPhase) (t : ℝ) :
    (envelope ho hv).n t ≤ (lane ho hv a).n (up (ratio c v) t) := by
  by_contra! h
  have hh := (envelope ho hv).lt_n.mp h
  exact ((lane ho hv a).edge _).not_ge ((reach_bottom ho hv a _).trans (up_mono _ hh))

lemma top_secant (ho : c.Opened U) (hv : 0 < v) (t : ℝ)
    (hs : up (ratio c v) t < s) (n : ℕ) :
    ((envelope ho hv).n t:ℝ) ≤ (book ho hv n).n s/((n+2:ℕ):ℝ) +
      (allowance ho hv s/(s-up (ratio c v) t))/(n+2:ℕ) := by
  let T := up (ratio c v) t
  have hi (i : Fin (n+2)) :
      (envelope ho hv).n t * (s-T) ≤
      (lane ho hv (Grid.phase one i)).mean s - (lane ho hv (Grid.phase one i)).mean T := by
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rise_lane ho hv _ t))
      (sub_nonneg.mpr hs.le)).trans ((lane ho hv _).secant _ _)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change _ ≤ phaseSum ho hv one (n+2) s - phaseSum ho hv one (n+2) T at hh
  have hm : (book ho hv n).mean T ≤ phaseSum ho hv one (n+2) T :=
    reverse ho hv one (Nat.succ_pos _) T
  have hb : phaseSum ho hv one (n+2) s - allowance ho hv s ≤
      (book ho hv n).mean s := forward ho hv ((sq_nonneg _).trans hs.le) one n
  have hq : (0:ℝ) < (n+2:ℕ) := by positivity
  change T < s at hs
  rw [← add_div,le_div_iff₀' hq,← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hs)]
  linarith only [hh,hm,hb,(book ho hv n).secant s T]

end FlatContainers.Phase.Cells
