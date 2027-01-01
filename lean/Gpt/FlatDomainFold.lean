import Gpt.FlatDomainBands
import Gpt.FlatDomainVector

/-!
Physical interface for a periodically folded planar family.
The cut set is defined here. Its openness, removed area, missing
periodic line and simultaneous gain are consequences of the data.
-/
noncomputable section
namespace FlatContainers.Plane
open Real MeasureTheory Set Sections Variational
open scoped ENNReal Pointwise

variable {U V Y : Region} {P t E : ℝ} {a : Bool} {N n : ℕ}

structure Fold (U : Region) (a : Bool) (P : ℝ) where
  f : Family
  period : f.length = P
  chart : Point → ℝ
  occupied : ∀ A : Set ℝ, MeasurableSet A →
    area (U ∩ (chart ⁻¹' A)) = f.occupied.real A
  continuous : ∀ {N} (p : Partition f.B N), ContinuousOn (p.δ ∘ chart) U
  section_at : ∀ s ∈ Ioo 0 f.B, ∃ l : ℝ,
    ∀ x ∈ U, ∀ j : ℤ, coord a x = l+(j:ℝ)*P → chart x = s

namespace Fold
variable (F : Fold U a P) {p : Partition F.f.B N}

def survivor (p : Partition F.f.B N) (t : ℝ) :=
  U ∩ (F.chart ⁻¹' {s | p.δ s < t})

lemma subset : F.survivor p t ⊆ U := inter_subset_left

lemma regular (hu : Body U) : Regular (F.survivor p t) := by
  refine hu.toRegular.subset F.subset ?_
  exact (F.continuous p).isOpen_inter_preimage hu.opens isOpen_Iio

lemma area_survivor :
    area (F.survivor p t) = 1 - mass F.f.occupied p.δ t := by
  let A := {s | t ≤ p.δ s}
  have hm : MeasurableSet A := measurableSet_le measurable_const p.continuous.measurable
  have he : {s | p.δ s < t} = Aᶜ := by ext s; simp [A]
  rw [survivor,he,F.occupied _ hm.compl,measureReal_compl hm,F.f.occupied_univ]
  rfl

lemma body (hu : Body U) (ht : F.f.GoodCut p t) : Body (F.survivor p t) := by
  refine ⟨F.regular hu,Set.ne_empty_iff_nonempty.mp ?_⟩
  intro he
  have hh : 0 < area (F.survivor p t) :=
    F.area_survivor.symm ▸ sub_pos.mpr ht.survives
  simp [he,area] at hh

lemma missing (ht : F.f.GoodCut p t) : Gap (F.survivor p t) a P := by
  obtain ⟨i,hi,hl,hcut⟩ := ht.interval
  let s := p.edge i+t
  have hs : s ∈ Ioo 0 F.f.B :=
    ⟨add_pos_of_nonneg_of_pos (p.bounds hi.le).1 ht.positive,
      hl.trans ((sub_lt_self _ ht.positive).trans_le (p.bounds hi).2)⟩
  obtain ⟨l,h⟩ := F.section_at s hs
  refine ⟨l,?_⟩
  intro x hx j he
  have hlt : p.δ (F.chart x) < t := hx.2
  rw [h x hx.1 j he] at hlt
  exact hlt.not_ge (hcut _ ⟨le_rfl,hl.le⟩)

def Realizes (S : Spectrum) (n : ℕ) (E : ℝ)
    (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Prop :=
  ∀ p : Partition F.f.B (Slices.arcs E), F.f.EqualMass p →
    ∀ t, 0 < t → Body (F.survivor p t) → ∃ T : Form H K,
      (∀ j, 1 ≤ j → j ≤ n → T.level j = S.value (F.survivor p t) j) ∧
      Compatible F.f p t T (S.value U) n

end Fold

namespace Spectrum
variable (S : Spectrum)

/-- The primitive analytical hypotheses at a given period. -/
def SectionData (U : Region) (n : ℕ) (E : ℝ) (a : Bool) (P : ℝ)
    (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Prop :=
  Gap U a P ∨ ∃ F : Fold U a P, F.Realizes S n E H K

def Saved (U Y : Region) (n : ℕ) :=
  ∀ i, 1 ≤ i → i ≤ n →
    area Y*S.value Y i ≤ (1-(1-area Y)/100)*S.value U i

theorem cut {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (hu : UnitArea U) (hn : 1 ≤ n) (hE : S.value U n ≤ E)
    (hp : Slices.price E ≤ P^2) (hd : S.SectionData U n E a P H K) :
    ∃ Y, Body Y ∧ Y ⊆ U ∧ Gap Y a P ∧ S.Saved U Y n := by
  rcases hd with hg|⟨F,hF⟩
  · exact ⟨U,hu.toBody,Subset.rfl,hg,fun _ _ _ => by simp [hu.unit]⟩
  have hv (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) : 18 ≤ S.value U j ∧ S.value U j ≤ E :=
    ⟨(S.lower hu).trans (S.mono hu.toBody le_rfl hj),
      (S.mono hu.toBody hj hj').trans hE⟩
  have ho : MonotoneOn (S.value U) (Icc 1 n) :=
    fun _ hi _ _ hij => S.mono hu.toBody hi.1 hij
  obtain ⟨p,he,t,ht,hall⟩ := common_vector (f := F.f) H K ((hv n hn le_rfl).1.trans hE)
    (by rwa [F.period])
  have hy := F.body hu.toBody ht
  obtain ⟨T,hw,hc⟩ := hF p he t ht.positive hy
  refine ⟨_,hy,F.subset,F.missing ht,?_⟩
  intro i hi hin
  rw [F.area_survivor,sub_sub_cancel,← hw i hi hin]
  exact (hall n (S.value U) T hv ho hc i hi hin).2

end Spectrum
end FlatContainers.Plane
