import Gpt.FlatDomainSobTrials
import Gpt.FlatDomainDiameter

/-!
Here the variational level is the actual graph-closure Dirichlet level
on the plane. Compact-core approximation and exhaustion are proved
without assumptions on a spectral resolution.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

abbrev H := Wave ℂ (volume : Measure Point)
abbrev K := Grad ℂ (volume : Measure Point) 2

def axes : Fin 2 → Point := ![(1,0),(0,1)]

def form (U : Region) : Form H K := full volume axes U

def eigen (U : Region) (j : ℕ) := (form U).level j

variable {U V : Region} {j n : ℕ} {S : Spectrum}

lemma core (U : Region) (j : ℕ) :
    eigen U j = sInf (Spectrum.coreCosts (smooth volume axes) U j) :=
  core_law volume axes U j

lemma trials (hu : Body U) (j : ℕ) :
    (Spectrum.coreCosts (smooth volume axes) U j).Nonempty :=
  compact_trials volume axes hu.opens hu.inhabited j

lemma antitone (hv : Body V) (hs : V ⊆ U) (j : ℕ) : eigen U j ≤ eigen V j := by
  rw [core,core]
  refine le_csInf (trials hv j) ?_
  rintro b ⟨L,hl,hv',hb⟩
  exact csInf_le (prices_bdd volume axes U j) ⟨L,hl,hv'.trans hs,hb⟩

theorem exhaustion (hu : Body U) (j : ℕ) (c : Point) (hc : c ∈ U) :
    Tendsto (fun m : ℕ => eigen (U ∩ Metric.ball c ((m:ℝ)+1)) j) atTop (𝓝 (eigen U j)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b,⟨L,hl,hs,hb⟩,hε'⟩ :
      ∃ b ∈ Spectrum.coreCosts (smooth volume axes) U j, b < eigen U j + ε := by
    by_contra! h
    have hh := le_csInf (trials hu j) h
    rw [← core] at hh
    linarith
  obtain ⟨R,hR⟩ := hl.isBounded.subset_ball c
  obtain ⟨M,hM⟩ := exists_nat_gt R
  refine ⟨M,?_⟩
  intro m hm
  let V := U ∩ Metric.ball c ((m:ℝ)+1)
  have hv : Body V := ⟨hu.toRegular.subset inter_subset_left (hu.opens.inter Metric.isOpen_ball),
    ⟨c,hc,Metric.mem_ball_self (by positivity)⟩⟩
  have hh : R ≤ (m:ℝ)+1 :=
    le_trans hM.le ((show (M:ℝ) ≤ m by exact_mod_cast hm).trans (by linarith))
  have hl' : L ⊆ V := subset_inter hs (hR.trans (Metric.ball_subset_ball hh))
  have hupper : eigen V j ≤ b := by
    rw [core]
    exact csInf_le (prices_bdd volume axes V j) ⟨L,hl,hl',hb⟩
  change dist (eigen V j) (eigen U j) < ε
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (antitone hv inter_subset_left j))]
  linarith only [hupper,hε']

/-- The remaining spectral input uses the actual variational levels
only at positive indices and on nonempty open sets of finite area. -/
def Represents (S : Spectrum) := ∀ {U j}, Body U → 1 ≤ j → S.value U j = eigen U j

def coordinateCore (hs : Represents S)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (S.value U))) :
    S.Core H K where
  A := smooth volume axes
  trial := fun h _ => trials h _
  law := fun {U j} h hj => (hs h hj).trans (core U j)
  coordinates := hc

theorem replace (hs : Represents S)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (S.value U)))
    (data : S.Inputs H K) (sine : S.Sine H K) (hu : Body U) (hn : 1 ≤ n) :
    ∃ Y, Body Y ∧ area Y = area U ∧ Y ⊆ square (Real.sqrt (375*area U*n/8)) ∧
      ∀ j, 1 ≤ j → j ≤ n → eigen Y j ≤ eigen U j := by
  obtain ⟨Y,hy,ha,hf,hle⟩ := Spectrum.physical_unrestricted data (coordinateCore hs hc) sine hu hn
  refine ⟨Y,hy,ha,hf,?_⟩
  intro j hj hjn
  rw [← hs hy hj,← hs hu hj]
  exact hle j hj hjn

theorem size (hs : Represents S)
    (hc : ∀ {U}, Body U → Bornology.IsBounded U → Nonempty (Riesz.Coordinates (S.value U)))
    (data : S.Inputs H K) (sine : S.Sine H K) (iso : S.Isotropic)
    (hu : Body U) (hn : 1 ≤ n)
    (h : ∀ V, Body V → area V = area U → ¬∀ i, 1 ≤ i → i ≤ n → eigen V i < eigen U i) :
    Spectrum.Size U n (75*(n:ℝ)) := by
  have hm : S.Minimal n U := by
    intro V hv ha h'
    refine h V hv ha ?_
    intro i hi hin
    rw [← hs hv hi,← hs hu hi]
    exact h' i hi hin
  exact hm.universal_size data iso (coordinateCore hs hc) sine hu hn

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.exhaustion
#print axioms FlatContainers.Plane.Dirichlet.replace
#print axioms FlatContainers.Plane.Dirichlet.size
