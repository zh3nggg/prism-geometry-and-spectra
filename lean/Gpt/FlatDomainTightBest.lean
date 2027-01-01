import Gpt.FlatDomainTightTransport

/-!
Right continuity of the floor quota gives a square in which every
sufficiently good competitor can be replaced without loss. No existence
of an optimizer or continuity of eigenvalues with respect to the set
is required.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Quota
open Real MeasureTheory Set Filter Sections Slices Variational Sob Metric Envelope Dirichlet Aperture
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

variable {U Y : Region} {s V E : ℝ} {d j n : ℕ}

def compactSide (V : ℝ) (n : ℕ) := Real.sqrt (V*room (best n))

def nextPrice (n : ℕ) := 12*((Footprint.quota (best n):ℝ)+1)

lemma next_gt (n : ℕ) : best n < nextPrice n := by
  have hh : best n/12 < (Footprint.quota (best n):ℝ)+1 := Nat.lt_floor_add_one _
  unfold nextPrice
  linarith only [hh]

lemma right (h : 0 ≤ E) (he : E < nextPrice n) : room E ≤ room (best n) := by
  have hh : (Footprint.quota E:ℝ) ≤ E/12 := Nat.floor_le (by positivity)
  have hq : (Footprint.quota E:ℝ) < ((Footprint.quota (best n)+1:ℕ):ℝ) := by
    unfold nextPrice at he
    push_cast
    linarith only [hh,he]
  have hk : Footprint.quota E ≤ Footprint.quota (best n) :=
    Nat.lt_succ_iff.mp (Nat.cast_lt.mp hq)
  have hc := Family.Aperture.cost_pos
  unfold room Footprint.allowance Family.Aperture.improved
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk)
    (by norm_num)) (by positivity)

lemma compressed (hu : UnitArea U) (hv : 0 < V) (hn : 1 ≤ n)
    (he : Dirichlet.eigen U n < nextPrice n) :
    ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square (compactSide V n) ∧
      V*Dirichlet.eigen Y n ≤ Dirichlet.eigen U n := by
  let t := Real.sqrt V
  have ht : 0 < t := Real.sqrt_pos.mpr hv
  have ht' : t^2 = V := Real.sq_sqrt hv.le
  have hx := hu.toBody.scale ht
  have ha : area (t • U) = V := by rw [area_scale ht,hu.unit,mul_one,ht']
  have hh : area (t • U)*Dirichlet.eigen (t • U) n = Dirichlet.eigen U n := by
    rw [ha,← ht',Dirichlet.scale hu.toBody ht]
  obtain ⟨Y,hy,hy',hs,h⟩ := planar hx hn hh.le
  rw [ha] at hs hh
  refine ⟨Y,hy,hy'.trans ha,hs.trans (Endpoint.expand ?_),?_⟩
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (right (Dirichlet.nonneg hu.toBody n) he) hv.le)
  · exact (mul_le_mul_of_nonneg_left (h n hn le_rfl) hv.le).trans_eq hh

theorem near (hv : 0 < V) (hn : 1 ≤ n) (hs : best n < s) :
    ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square (compactSide V n) ∧
      V*Dirichlet.eigen Y n < s := by
  obtain ⟨x,⟨U,hu,rfl⟩,hx⟩ :=
    exists_lt_of_csInf_lt (exists_prices n) (lt_min hs (next_gt n))
  obtain ⟨Y,hy,ha,hi,he⟩ := compressed hu hv hn (lt_min_iff.mp hx).2
  exact ⟨Y,hy,ha,hi,he.trans_lt (lt_min_iff.mp hx).1⟩


lemma at_best (T : Twist d) (hd : 1 ≤ d) (hj : 1 ≤ j) (hi : index d j = n)
    (hu : qualifies T.base V U) (hp : V*need (best n) ≤ T.P^2)
    (he : V*T.level U j ≤ best n) :
    best n ≤ V*T.level U j ∧ best n ∈ prices n ∧ ¬T.base.Across U := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  have he' : 18 ≤ best n := le_trans (by norm_num) (ground hn)
  obtain ⟨Y,hy,ha,_,h⟩ := Quota.compare T hu.1 hd hj he'
    (by rw [hu.2]; exact he) (by rw [hu.2]; exact hp)
  have hv := ha.trans hu.2
  have h₀ := lower hy hn
  rw [hv] at h₀
  have h₁ := h j hj le_rfl
  rw [Dirichlet.Vector.repeated hy hd hj,hi] at h₁
  have hv' : 0 < V := hv ▸ hy.pos
  have h₂ := mul_le_mul_of_nonneg_left h₁.1 hv'.le
  refine ⟨h₀.trans h₂,⟨normal Y,normal_unit hy,?_⟩,?_⟩
  · have hh : Dirichlet.eigen (normal Y) n = area Y*Dirichlet.eigen Y n :=
      Endpoint.S.value_normal hy hn
    rw [hh,hv]
    exact le_antisymm (h₂.trans he) h₀
  · intro hm
    exact (h₀.trans_lt (mul_lt_mul_of_pos_left (h₁.2 hm) hv')).not_ge he

theorem pointwise (T : Twist d) (hd : 1 ≤ d) (hj : 1 ≤ j) (hi : index d j = n)
    (hu : qualifies T.base V U) (hp : V*need (best n) ≤ T.P^2) :
    best n ≤ V*T.level U j ∧ (T.base.Across U → best n < V*T.level U j) := by
  rcases le_or_gt (V*T.level U j) (best n) with he|he
  · obtain ⟨hh,_,hn⟩ := at_best T hd hj hi hu hp he
    exact ⟨hh,fun h => (hn h).elim⟩
  · exact ⟨he.le,fun _ => he⟩

lemma recover (c : Deck) (hv : 0 < V) (hp : V*need (best n) ≤ c.P^2)
    (hy : Body Y) (ha : area Y = V) (hs : Y ⊆ square (compactSide V n)) :
    qualifies c V (c.repeatSet Y) ∧ ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j,
      1 ≤ j → index d j = n →
      best n ≤ V*(c.bundle a).level (c.repeatSet Y) j ∧
        V*(c.bundle a).level (c.repeatSet Y) j ≤ V*Dirichlet.eigen Y n := by
  obtain ⟨ho,he,_⟩ := c.embed hy hs (Real.sqrt_le_iff.mpr ⟨c.pos.le,(mul_le_mul_of_nonneg_left (need_floor _) hv.le).trans hp⟩)
  have hq : qualifies c V (c.repeatSet Y) := ⟨ho,by rwa [he]⟩
  refine ⟨hq,?_⟩
  intro d hd a j hj hi
  have hh : qualifies (c.bundle a).base V (c.repeatSet Y) :=
    ⟨c.periodic_bundle ho a,hq.2⟩
  refine ⟨(Quota.pointwise (c.bundle a) hd hj hi hh hp).1,mul_le_mul_of_nonneg_left ?_ hv.le⟩
  have h := (c.bundle a).reverse hh.1 hd hj
  change (c.bundle a).level (c.repeatSet Y) j ≤
    Dirichlet.Vector.level d (c.slit (c.repeatSet Y) 0) j at h
  rwa [he,Dirichlet.Vector.repeated hy hd hj,hi] at h

theorem uniform (c : Deck) (hv : 0 < V) (hn : 1 ≤ n) (hp : V*need (best n) ≤ c.P^2)
    (hs : best n < s) :
    ∃ U, qualifies c V U ∧ ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j,
      1 ≤ j → index d j = n →
        best n ≤ V*(c.bundle a).level U j ∧ V*(c.bundle a).level U j < s := by
  obtain ⟨Y,hy,ha,hf,he⟩ := Quota.near hv hn hs
  obtain ⟨hu,h⟩ := Quota.recover c hv hp hy ha hf
  exact ⟨_,hu,fun d hd a j hj hi =>
    ⟨(h d hd a j hj hi).1,(h d hd a j hj hi).2.trans_lt he⟩⟩

theorem simultaneous (c : Deck) (hv : 0 < V) (hn : 1 ≤ n)
    (hp : V*need (best n) ≤ c.P^2) (ha : best n ∈ prices n) :
    ∃ U, qualifies c V U ∧ ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j,
      1 ≤ j → index d j = n → V*(c.bundle a).level U j = best n := by
  obtain ⟨X,hx,hx'⟩ := ha
  obtain ⟨Y,hy,ha,hf,he⟩ := compressed hx hv hn (hx'.trans_lt (next_gt n))
  rw [hx'] at he
  obtain ⟨hu,h⟩ := Quota.recover c hv hp hy ha hf
  exact ⟨_,hu,fun d hd a j hj hi =>
    le_antisymm ((h d hd a j hj hi).2.trans he) (h d hd a j hj hi).1⟩

theorem infimum (T : Twist d) (hv : 0 < V) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hi : index d j = n) (hp : V*need (best n) ≤ T.P^2) :
    sInf (outcomes T V j) = best n ∧ (best n ∈ outcomes T V j ↔ best n ∈ prices n) := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  have hl : best n ∈ lowerBounds (outcomes T V j) := by
    rintro _ ⟨U,hu,rfl⟩
    exact (pointwise T hd hj hi hu hp).1
  have h (s : ℝ) (hs : best n < s) : ∃ t ∈ outcomes T V j, t < s := by
    obtain ⟨U,hu,h⟩ := Quota.uniform T.base hv hn hp hs
    exact ⟨_,⟨U,hu,rfl⟩,(h d hd T.α j hj hi).2⟩
  constructor
  · obtain ⟨x,hx,_⟩ := h (best n+1) (lt_add_one _)
    refine le_antisymm ?_ (le_csInf ⟨x,hx⟩ hl)
    by_contra! hlt
    obtain ⟨y,hy,hy'⟩ := h _ hlt
    exact hy'.not_ge (csInf_le ⟨_,hl⟩ hy)
  · constructor
    · rintro ⟨U,hu,he⟩
      exact (at_best T hd hj hi hu hp he.le).2.1
    · intro ha
      obtain ⟨U,hu,h⟩ := Quota.simultaneous T.base hv hn hp ha
      exact ⟨U,hu,h d hd T.α j hj hi⟩

theorem numerical (T : Twist d) (hv : 0 < V) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hi : index d j = n) (hp : 10*V*n ≤ T.P^2) :
    sInf (outcomes T V j) = best n ∧ (best n ∈ outcomes T V j ↔ best n ∈ prices n) := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  apply Quota.infimum T hv hd hj hi
  have hh := (need_lt (show 18 ≤ best n by linarith only [ground hn])).le.trans (individual hn)
  linarith only [hp,mul_le_mul_of_nonneg_left hh hv.le]

theorem transfer (T : Twist d) (hd : 1 ≤ d) (hj : 1 ≤ j) (hi : index d j = n)
    (hu : qualifies T.base V U) (hE : 12 < E) (hp : V*need E ≤ T.P^2) :
    ((∀ x ∈ prices n, E ≤ x) → E ≤ V*T.level U j) ∧
    ((∀ x ∈ prices n, E < x) → E < V*T.level U j) := by
  rcases le_or_gt (V*T.level U j) E with h|h
  · have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
    have har : arcs (max E 18) = arcs E := by
      by_cases hh : 18 ≤ E
      · rw [max_eq_left hh]
      · rw [max_eq_right (not_le.mp hh).le]
        have h₂ : arcs E ≤ 2 := Nat.ceil_le.mpr (by push_cast; linarith only [hh])
        have h₃ : 2 ≤ arcs E := by
          exact Nat.succ_le_of_lt (by
            by_contra! h'
            have hh' : E/12 ≤ (↑(1:ℕ):ℝ) := Nat.ceil_le.mp h'
            push_cast at hh'
            linarith only [hh',hE])
        rw [le_antisymm h₂ h₃]
        refine le_antisymm (Nat.ceil_le.mpr (by norm_num)) ?_
        apply Nat.succ_le_of_lt
        by_contra! hlow
        have hbad : (18:ℝ)/12 ≤ (↑(1:ℕ):ℝ) := Nat.ceil_le.mp hlow
        norm_num at hbad
    have hh : need (max E 18) = need E := by unfold need; rw [har]
    obtain ⟨Y,hy,ha,_,h'⟩ := Quota.compare T hu.1 hd hj (le_max_right E 18)
      (by rw [hu.2]; exact h.trans (le_max_left _ _)) (by rw [hu.2,hh]; exact hp)
    have hv := ha.trans hu.2
    have hm : V*Dirichlet.eigen Y n ∈ prices n := by
      exact ⟨normal Y,normal_unit hy,by rw [← hv]; exact Endpoint.S.value_normal hy hn⟩
    have h₁ := h' j hj le_rfl
    rw [Dirichlet.Vector.repeated hy hd hj,hi] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁.1 (show 0 ≤ V by rw [← hv]; exact hy.pos.le)
    exact ⟨fun h₀ => (h₀ _ hm).trans h₂,fun h₀ => (h₀ _ hm).trans_le h₂⟩
  · exact ⟨fun _ => h.le,fun _ => h⟩

theorem polya (T : Twist d) (hd : 1 ≤ d) (hj : 1 ≤ j) (hi : index d j = n)
    (hu : qualifies T.base V U) (hp : V*need (4*π*n) ≤ T.P^2) :
    ((∀ x ∈ prices n, 4*π*n ≤ x) → 4*π*n ≤ V*T.level U j) ∧
    ((∀ x ∈ prices n, 4*π*n < x) → 4*π*n < V*T.level U j) := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply Quota.transfer T hd hj hi hu
  · linarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left hn' Real.pi_pos.le]
  · exact hp

open Holonomy
universe u

def contained (V : ℝ) (n : ℕ) :=
  {x : ℝ | ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square (compactSide V n) ∧ V*Dirichlet.eigen Y n = x}

theorem square_optimal (hv : 0 < V) (hn : 1 ≤ n) :
    sInf (Quota.contained V n) = best n ∧ (best n ∈ contained V n ↔ best n ∈ prices n) := by
  have hs : contained V n ⊆ prices n := by
    rintro _ ⟨Y,hy,rfl,_,rfl⟩
    exact ⟨normal Y,normal_unit hy,Endpoint.S.value_normal hy hn⟩
  have hl : best n ∈ lowerBounds (contained V n) := by
    intro x hx
    exact csInf_le ⟨_,bottom hn⟩ (hs hx)
  obtain ⟨Y,hy,ha,hi,_⟩ := Quota.near hv hn (lt_add_one _)
  constructor
  · refine le_antisymm ?_ (le_csInf ⟨_,Y,hy,ha,hi,rfl⟩ hl)
    by_contra! h
    obtain ⟨Z,hz,ha,hf,he⟩ := Quota.near hv hn h
    exact he.not_ge (csInf_le ⟨_,hl⟩ ⟨Z,hz,ha,hf,rfl⟩)
  · refine ⟨fun h => hs h,?_⟩
    rintro ⟨X,hx,hx'⟩
    obtain ⟨Z,hz,ha,hf,he⟩ := compressed hx hv hn (hx'.trans_lt (next_gt n))
    rw [hx'] at he
    exact ⟨Z,hz,ha,hf,le_antisymm he (hl ⟨Z,hz,ha,hf,rfl⟩)⟩

theorem operators (c : Deck) (hv : 0 < V) (hn : 1 ≤ n)
    (hp : V*need (best n) ≤ c.P^2) (hs : best n < s) :
    ∃ U, qualifies c V U ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → index r i = n →
          best n ≤ V*(model c R h).level U i ∧ V*(model c R h).level U i < s := by
  obtain ⟨U,hu,h⟩ := Quota.uniform c hv hn hp hs
  refine ⟨U,hu,?_⟩
  intro X _ _ _ R r hr h₀
  exact h r h₀ (Classical.choice (frame R hr)).α

theorem optimizers (c : Deck) (hv : 0 < V) (hn : 1 ≤ n)
    (hp : V*need (best n) ≤ c.P^2) (ha : best n ∈ prices n) :
    ∃ U, qualifies c V U ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → index r i = n → V*(model c R h).level U i = best n := by
  obtain ⟨U,hu,h⟩ := Quota.simultaneous c hv hn hp ha
  refine ⟨U,hu,?_⟩
  intro X _ _ _ R r hr h₀
  exact h r h₀ (Classical.choice (frame R hr)).α

end FlatContainers.Plane.Roll.Quota
#print axioms FlatContainers.Plane.Roll.Quota.compressed
#print axioms FlatContainers.Plane.Roll.Quota.near
#print axioms FlatContainers.Plane.Roll.Quota.pointwise
#print axioms FlatContainers.Plane.Roll.Quota.uniform
#print axioms FlatContainers.Plane.Roll.Quota.simultaneous
#print axioms FlatContainers.Plane.Roll.Quota.infimum
#print axioms FlatContainers.Plane.Roll.Quota.numerical
#print axioms FlatContainers.Plane.Roll.Quota.transfer
#print axioms FlatContainers.Plane.Roll.Quota.polya
#print axioms FlatContainers.Plane.Roll.Quota.square_optimal
#print axioms FlatContainers.Plane.Roll.Quota.operators
#print axioms FlatContainers.Plane.Roll.Quota.optimizers
