import Gpt.FlatDomainCylBundle
import Gpt.FlatDomainCylHolonomy

/-!
Enlarge a contained open set to exactly the required area inside
its square. No boundary regularity of the set is used.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Aperture
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

variable {U : Region} {s t L V : ℝ} {n : ℕ}

lemma box (hs : 0 ≤ s) :
    volume (square s) ≠ ⊤ ∧ area (square s) = s^2 := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Ioo 0 s ×ˢ Ioo 0 s) ≠ ⊤ ∧
    (((volume : Measure ℝ).prod (volume : Measure ℝ)) (Ioo 0 s ×ˢ Ioo 0 s)).toReal = _
  rw [Measure.prod_prod,Real.volume_Ioo,sub_zero,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs]
  exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,(sq s).symm⟩

def expand (U : Region) (L t : ℝ) := U ∪ (square L ∩ {p | p.1 < t})

lemma inside (hu : U ⊆ square L) : expand U L t ⊆ square L :=
  union_subset hu inter_subset_left

lemma strip_control (hu : U ⊆ square L) (hl : 0 ≤ L) (s t : ℝ) :
    area (expand U L s) ≤ area (expand U L t) + L*|s-t| := by
  let R : Region := Icc (min s t) (max s t) ×ˢ Ioo 0 L
  have he : expand U L s ⊆ expand U L t ∪ R := by
    rintro x (h|⟨hx,hs⟩)
    · exact Or.inl (Or.inl h)
    · by_cases ht : x.1 < t
      · exact Or.inl (Or.inr ⟨hx,ht⟩)
      · exact Or.inr ⟨⟨(min_le_right s t).trans (le_of_not_gt ht),
          le_trans (le_of_lt (show x.1 < s from hs)) (le_max_left s t)⟩,hx.2⟩
  have hr : volume R ≠ ⊤ ∧ area R = L*|s-t| := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Icc (min s t) (max s t) ×ˢ Ioo 0 L) ≠ ⊤ ∧
      (((volume : Measure ℝ).prod (volume : Measure ℝ))
        (Icc (min s t) (max s t) ×ˢ Ioo 0 L)).toReal = _
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Ioo,sub_zero,max_sub_min_eq_abs,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hl,ENNReal.toReal_ofReal (abs_nonneg _)]
    exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,by rw [abs_sub_comm t s,mul_comm]⟩
  rw [← hr.2]
  exact (measureReal_mono he (measure_union_ne_top
    (measure_ne_top_of_subset (inside hu) (box hl).1) hr.1)).trans (measureReal_union_le _ _)

lemma continuous_area (hu : U ⊆ square L) (hl : 0 ≤ L) :
    Continuous (fun t => area (expand U L t)) := by
  apply LipschitzWith.continuous (K := ⟨L,hl⟩)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (area (expand U L s)) (area (expand U L t)) ≤ L*dist s t
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have h := strip_control hu hl t s
  rw [abs_sub_comm t s] at h
  constructor <;> linarith only [strip_control hu hl s t,h]

theorem fill (hu : Body U) (hs : U ⊆ square L) (hl : 0 ≤ L)
    (h : area U ≤ V) (hv : V ≤ L^2) :
    ∃ Y, Body Y ∧ U ⊆ Y ∧ Y ⊆ square L ∧ area Y = V := by
  have h₀ : expand U L 0 = U := by
    refine union_eq_self_of_subset_right (fun x hx => ?_)
    exact (hx.1.1.1.not_gt hx.2).elim
  have h₁ : expand U L L = square L := by
    exact Subset.antisymm (inside hs) (fun _ hx => Or.inr ⟨hx,hx.1.2⟩)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hl (continuous_area hs hl).continuousOn
    (show V ∈ Icc (area (expand U L 0)) (area (expand U L L)) by
      rw [h₀,h₁,(box hl).2]
      exact ⟨h,hv⟩)
  have ho : IsOpen (expand U L t) :=
    hu.opens.union ((isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_fst continuous_const))
  exact ⟨_,⟨⟨ho,measure_ne_top_of_subset (inside hs) (box hl).1⟩,
    hu.inhabited.mono subset_union_left⟩,subset_union_left,inside hs,ht⟩

end FlatContainers.Plane.Roll.Aperture
#print axioms FlatContainers.Plane.Roll.Aperture.fill
end


/-!
The infimum can be tested inside the square at the exact endpoint,
even if it is not attained. Slight compression followed by area
restoration gives an explicit bound for each near optimizer.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Aperture
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

variable {U : Region} {s t L V E : ℝ} {n : ℕ}

def prices (n : ℕ) := {x : ℝ | ∃ Y, UnitArea Y ∧ Dirichlet.eigen Y n = x}

def best (n : ℕ) := sInf (prices n)
def side (V : ℝ) (n : ℕ) := Real.sqrt (247*V*best n/396)

lemma exists_prices (n : ℕ) : (prices n).Nonempty := ⟨_,_,unit_square,rfl⟩

lemma bottom (hn : 1 ≤ n) : (18.15:ℝ) ∈ lowerBounds (prices n) := by
  rintro _ ⟨U,hu,rfl⟩
  have hh := Dirichlet.first U hu.toBody
  rw [hu.unit,one_mul] at hh
  exact hh.trans (Dirichlet.ordered hu.toBody hn)

lemma ground (hn : 1 ≤ n) : 18.15 ≤ best n :=
  le_csInf (exists_prices n) (bottom hn)

lemma positive (hn : 1 ≤ n) : 0 < best n := lt_of_lt_of_le (by norm_num) (ground hn)

lemma lower (hu : Body U) (hn : 1 ≤ n) : best n ≤ area U*Dirichlet.eigen U n :=
  csInf_le (show BddBelow (prices n) from ⟨_,bottom hn⟩)
    ⟨normal U,normal_unit hu,Endpoint.S.value_normal hu hn⟩

lemma fits (hv : 0 < V) (hn : 1 ≤ n) : V ≤ side V n ^ 2 := by
  have hp := positive hn
  rw [side,Real.sq_sqrt (by positivity)]
  linarith only [hv,mul_le_mul_of_nonneg_left (ground hn) hv.le]

lemma compress (hu : UnitArea U) (hv : 0 < V) (hn : 1 ≤ n)
    (he : Dirichlet.eigen U n ≤ E) :
    ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square (side V n) ∧
      V*Dirichlet.eigen Y n ≤ E^2/best n := by
  have hh := lower hu.toBody hn
  rw [hu.unit,one_mul] at hh
  have hb := positive hn
  have hE := hb.trans_le (hh.trans he)
  let t := Real.sqrt (V*best n/E)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2 = V*best n/E := Real.sq_sqrt (by positivity)
  have htE : t^2*E = V*best n := by rw [ht',div_mul_cancel₀ _ hE.ne']
  have hs : t^2 ≤ V := (mul_le_mul_iff_left₀ hE).mp
    (htE.trans_le (mul_le_mul_of_nonneg_left (hh.trans he) hv.le))
  obtain ⟨Z,hz,ha,hz',hl⟩ := Endpoint.exact_window hu.toBody hn
    (show area U*Dirichlet.eigen U n ≤ E by rwa [hu.unit,one_mul])
  rw [hu.unit] at ha hz'
  have hf : t • Z ⊆ square (side V n) := by
    refine (scale_square hz' ht).trans (Endpoint.expand ?_)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ 247*1*E/396 by positivity),
      Real.sq_sqrt (show 0 ≤ 247*V*best n/396 by positivity)]
    linarith only [htE]
  have hv' : area (t • Z) ≤ V := by rwa [area_scale ht,ha,mul_one]
  obtain ⟨Y,hy,hy',hi,ha'⟩ := fill (hz.scale ht) hf (Real.sqrt_nonneg _) hv' (fits hv hn)
  refine ⟨Y,hy,ha',hi,?_⟩
  have hh' : t^2*Dirichlet.eigen Y n ≤ E := by
    apply (mul_le_mul_of_nonneg_left (Dirichlet.antitone (hz.scale ht) hy' n) (sq_nonneg t)).trans
    rw [Dirichlet.scale hz ht]
    exact (hl n hn le_rfl).trans he
  rw [le_div_iff₀ hb]
  calc
    _ = t^2*Dirichlet.eigen Y n * E := by rw [mul_right_comm (t^2) _ E,htE]; ring
    _ ≤ E*E := mul_le_mul_of_nonneg_right hh' hE.le
    _ = _ := (sq E).symm

theorem near (hv : 0 < V) (hn : 1 ≤ n) (hs : best n < s) :
    ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square (side V n) ∧
      V*Dirichlet.eigen Y n < s := by
  let E := Real.sqrt (s*best n)
  have hb := positive hn
  have hs' := hb.trans hs
  have hE : E^2 = s*best n := Real.sq_sqrt (by positivity)
  have hg : best n < E := by
    by_contra! h
    have hh := pow_le_pow_left₀ (show 0 ≤ E from Real.sqrt_nonneg _) h 2
    rw [hE,sq] at hh
    exact (mul_lt_mul_of_pos_right hs hb).not_ge hh
  obtain ⟨x,⟨U,hu,rfl⟩,hx⟩ := exists_lt_of_csInf_lt (exists_prices n) hg
  obtain ⟨Y,hy,ha,hi,he⟩ := compress hu hv hn (le_refl (Dirichlet.eigen U n))
  refine ⟨Y,hy,ha,hi,he.trans_lt ?_⟩
  rw [div_lt_iff₀ hb,← hE]
  exact pow_lt_pow_left₀ hx (Dirichlet.nonneg hu.toBody _) (by decide)

end FlatContainers.Plane.Roll.Aperture
#print axioms FlatContainers.Plane.Roll.Aperture.near
end


/-!
The planar infimum at index n controls every twisted entry of
ceiling index n. This includes the limiting period and unattained
planar infima. No discreteness or minimizer hypothesis is added.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Aperture
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

variable {U Y : Region} {s V : ℝ} {d j n : ℕ}

def qualifies (c : Deck) (V : ℝ) (U : Region) :=
  c.Opened U ∧ area (c.slit U 0) = V

def outcomes (T : Twist d) (V : ℝ) (j : ℕ) :=
  {x | ∃ U, qualifies T.base V U ∧ V*T.level U j = x}

lemma compare (T : Twist d) (hd : 1 ≤ d) (hj : 1 ≤ j) (hi : index d j = n)
    (hu : qualifies T.base V U) (hp : 247*V*best n/396 ≤ T.P^2)
    (he : V*T.level U j ≤ best n) :
    best n ≤ V*T.level U j ∧ best n ∈ prices n ∧ ¬T.base.Across U := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  have he' : 12 < best n := lt_of_lt_of_le (by norm_num) (ground hn)
  obtain ⟨Y,hy,ha,_,h⟩ := T.window hu.1 hd hj he'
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
    (hu : qualifies T.base V U) (hp : 247*V*best n/396 ≤ T.P^2) :
    best n ≤ V*T.level U j ∧ (T.base.Across U → best n < V*T.level U j) := by
  rcases le_or_gt (V*T.level U j) (best n) with he|he
  · obtain ⟨hh,_,hn⟩ := compare T hd hj hi hu hp he
    exact ⟨hh,fun h => (hn h).elim⟩
  · exact ⟨he.le,fun _ => he⟩

lemma recover (c : Deck) (hv : 0 < V) (hp : 247*V*best n/396 ≤ c.P^2)
    (hy : Body Y) (ha : area Y = V) (hs : Y ⊆ square (side V n)) :
    qualifies c V (c.repeatSet Y) ∧ ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j,
      1 ≤ j → index d j = n →
      best n ≤ V*(c.bundle a).level (c.repeatSet Y) j ∧
        V*(c.bundle a).level (c.repeatSet Y) j ≤ V*Dirichlet.eigen Y n := by
  obtain ⟨ho,he,_⟩ := c.embed hy hs (Real.sqrt_le_iff.mpr ⟨c.pos.le,hp⟩)
  have hq : qualifies c V (c.repeatSet Y) := ⟨ho,by rwa [he]⟩
  refine ⟨hq,?_⟩
  intro d hd a j hj hi
  have hh : qualifies (c.bundle a).base V (c.repeatSet Y) :=
    ⟨c.periodic_bundle ho a,hq.2⟩
  refine ⟨(pointwise (c.bundle a) hd hj hi hh hp).1,mul_le_mul_of_nonneg_left ?_ hv.le⟩
  have h := (c.bundle a).reverse hh.1 hd hj
  change (c.bundle a).level (c.repeatSet Y) j ≤
    Dirichlet.Vector.level d (c.slit (c.repeatSet Y) 0) j at h
  rwa [he,Dirichlet.Vector.repeated hy hd hj,hi] at h

theorem uniform (c : Deck) (hv : 0 < V) (hn : 1 ≤ n) (hp : 247*V*best n/396 ≤ c.P^2)
    (hs : best n < s) :
    ∃ U, qualifies c V U ∧ ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j,
      1 ≤ j → index d j = n →
        best n ≤ V*(c.bundle a).level U j ∧ V*(c.bundle a).level U j < s := by
  obtain ⟨Y,hy,ha,hf,he⟩ := near hv hn hs
  obtain ⟨hu,h⟩ := recover c hv hp hy ha hf
  exact ⟨_,hu,fun d hd a j hj hi =>
    ⟨(h d hd a j hj hi).1,(h d hd a j hj hi).2.trans_lt he⟩⟩

theorem simultaneous (c : Deck) (hv : 0 < V) (hn : 1 ≤ n)
    (hp : 247*V*best n/396 ≤ c.P^2) (ha : best n ∈ prices n) :
    ∃ U, qualifies c V U ∧ ∀ d, 1 ≤ d → ∀ (a : Fin d → Phase) j,
      1 ≤ j → index d j = n → V*(c.bundle a).level U j = best n := by
  obtain ⟨X,hx,hx'⟩ := ha
  obtain ⟨Y,hy,ha,hf,he⟩ := compress hx hv hn hx'.le
  rw [sq,mul_div_cancel_right₀ _ (positive hn).ne'] at he
  obtain ⟨hu,h⟩ := recover c hv hp hy ha hf
  exact ⟨_,hu,fun d hd a j hj hi =>
    le_antisymm ((h d hd a j hj hi).2.trans he) (h d hd a j hj hi).1⟩

theorem infimum (T : Twist d) (hv : 0 < V) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hi : index d j = n) (hp : 247*V*best n/396 ≤ T.P^2) :
    sInf (outcomes T V j) = best n ∧ (best n ∈ outcomes T V j ↔ best n ∈ prices n) := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  have hl : best n ∈ lowerBounds (outcomes T V j) := by
    rintro _ ⟨U,hu,rfl⟩
    exact (pointwise T hd hj hi hu hp).1
  have h (s : ℝ) (hs : best n < s) : ∃ t ∈ outcomes T V j, t < s := by
    obtain ⟨U,hu,h⟩ := uniform T.base hv hn hp hs
    exact ⟨_,⟨U,hu,rfl⟩,(h d hd T.α j hj hi).2⟩
  constructor
  · obtain ⟨x,hx,_⟩ := h (best n+1) (lt_add_one _)
    refine le_antisymm ?_ (le_csInf ⟨x,hx⟩ hl)
    by_contra! hlt
    obtain ⟨y,hy,hy'⟩ := h _ hlt
    exact hy'.not_ge (csInf_le ⟨_,hl⟩ hy)
  · constructor
    · rintro ⟨U,hu,he⟩
      exact (compare T hd hj hi hu hp he.le).2.1
    · intro ha
      obtain ⟨U,hu,h⟩ := simultaneous T.base hv hn hp ha
      exact ⟨U,hu,h d hd T.α j hj hi⟩

end FlatContainers.Plane.Roll.Aperture
#print axioms FlatContainers.Plane.Roll.Aperture.pointwise
#print axioms FlatContainers.Plane.Roll.Aperture.uniform
#print axioms FlatContainers.Plane.Roll.Aperture.simultaneous
#print axioms FlatContainers.Plane.Roll.Aperture.infimum
end


/-!
Numerical sufficiency and transfer of lower bounds, at the exact
endpoint of each sufficient inequality. The transfer statements
are conditional on the corresponding scalar planar bounds.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Aperture
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

variable {U : Region} {s V E : ℝ} {d j n : ℕ}

theorem ceiling (hn : 1 ≤ n) : best n ≤ 2*π^2*n := by
  by_cases he : n = 2
  · subst n
    have hh := lower TwoShapes.long_unit.toBody hn
    rw [TwoShapes.long_unit.unit,one_mul] at hh
    norm_num
    linarith only [hh,TwoShapes.long_second]
  · have hh := lower unit_square.toBody hn
    rw [unit_square.unit,one_mul] at hh
    exact hh.trans (TwoShapes.square_bound hn he)

theorem numerical (T : Twist d) (hv : 0 < V) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hi : index d j = n) (hp : 247*π^2*V*n/198 ≤ T.P^2) :
    sInf (outcomes T V j) = best n ∧ (best n ∈ outcomes T V j ↔ best n ∈ prices n) := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  apply infimum T hv hd hj hi
  linarith only [hp,mul_le_mul_of_nonneg_left (ceiling hn) hv.le]

theorem transfer (T : Twist d) (hd : 1 ≤ d) (hj : 1 ≤ j) (hi : index d j = n)
    (hu : qualifies T.base V U) (hE : 12 < E) (hp : 247*V*E/396 ≤ T.P^2) :
    ((∀ x ∈ prices n, E ≤ x) → E ≤ V*T.level U j) ∧
    ((∀ x ∈ prices n, E < x) → E < V*T.level U j) := by
  rcases le_or_gt (V*T.level U j) E with h|h
  · have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
    obtain ⟨Y,hy,ha,_,h'⟩ := T.window hu.1 hd hj hE
      (by rw [hu.2]; exact h) (by rw [hu.2]; exact hp)
    have hv := ha.trans hu.2
    have hm : V*Dirichlet.eigen Y n ∈ prices n := by
      exact ⟨normal Y,normal_unit hy,by rw [← hv]; exact Endpoint.S.value_normal hy hn⟩
    have h₁ := h' j hj le_rfl
    rw [Dirichlet.Vector.repeated hy hd hj,hi] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁.1 (show 0 ≤ V by rw [← hv]; exact hy.pos.le)
    exact ⟨fun h₀ => (h₀ _ hm).trans h₂,fun h₀ => (h₀ _ hm).trans_le h₂⟩
  · exact ⟨fun _ => h.le,fun _ => h⟩

theorem polya (T : Twist d) (hd : 1 ≤ d) (hj : 1 ≤ j) (hi : index d j = n)
    (hu : qualifies T.base V U) (hp : 247*π*V*n/99 ≤ T.P^2) :
    ((∀ x ∈ prices n, 4*π*n ≤ x) → 4*π*n ≤ V*T.level U j) ∧
    ((∀ x ∈ prices n, 4*π*n < x) → 4*π*n < V*T.level U j) := by
  have hn : 1 ≤ n := hi ▸ (show 1 ≤ index d j from Nat.succ_pos _)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply transfer T hd hj hi hu
  · linarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left hn' Real.pi_pos.le]
  · linarith only [hp]

end FlatContainers.Plane.Roll.Aperture
#print axioms FlatContainers.Plane.Roll.Aperture.ceiling
#print axioms FlatContainers.Plane.Roll.Aperture.numerical
#print axioms FlatContainers.Plane.Roll.Aperture.transfer
#print axioms FlatContainers.Plane.Roll.Aperture.polya
end


/-!
Square and coordinate-free cylinder infima. For each tolerance a
single cylinder competitor works for all finite-dimensional unitary
operators at once. The same quantifier order holds for minimizers.
-/
noncomputable section
namespace FlatContainers.Plane.Roll.Aperture
open Real MeasureTheory Set Filter Variational Sob Metric Envelope Dirichlet Holonomy
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace ContDiff

universe u

variable {U : Region} {s V : ℝ} {d j n : ℕ}

def contained (V : ℝ) (n : ℕ) :=
  {x : ℝ | ∃ Y, Body Y ∧ area Y = V ∧ Y ⊆ square (side V n) ∧ V*Dirichlet.eigen Y n = x}

theorem square_optimal (hv : 0 < V) (hn : 1 ≤ n) :
    sInf (contained V n) = best n ∧ (best n ∈ contained V n ↔ best n ∈ prices n) := by
  have hs : contained V n ⊆ prices n := by
    rintro _ ⟨Y,hy,rfl,_,rfl⟩
    exact ⟨normal Y,normal_unit hy,Endpoint.S.value_normal hy hn⟩
  have hl : best n ∈ lowerBounds (contained V n) := by
    intro x hx
    exact csInf_le ⟨_,bottom hn⟩ (hs hx)
  obtain ⟨Y,hy,ha,hi,_⟩ := near hv hn (lt_add_one _)
  constructor
  · refine le_antisymm ?_ (le_csInf ⟨_,Y,hy,ha,hi,rfl⟩ hl)
    by_contra! h
    obtain ⟨Z,hz,ha,hf,he⟩ := near hv hn h
    exact he.not_ge (csInf_le ⟨_,hl⟩ ⟨Z,hz,ha,hf,rfl⟩)
  · refine ⟨fun h => hs h,?_⟩
    rintro ⟨X,hx,hx'⟩
    obtain ⟨Z,hz,ha,hf,he⟩ := compress hx hv hn hx'.le
    rw [sq,mul_div_cancel_right₀ _ (positive hn).ne'] at he
    exact ⟨Z,hz,ha,hf,le_antisymm he (hl ⟨Z,hz,ha,hf,rfl⟩)⟩

theorem operators (c : Deck) (hv : 0 < V) (hn : 1 ≤ n)
    (hp : 247*V*best n/396 ≤ c.P^2) (hs : best n < s) :
    ∃ U, qualifies c V U ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → index r i = n →
          best n ≤ V*(model c R h).level U i ∧ V*(model c R h).level U i < s := by
  obtain ⟨U,hu,h⟩ := uniform c hv hn hp hs
  refine ⟨U,hu,?_⟩
  intro X _ _ _ R r hr h₀
  exact h r h₀ (Classical.choice (frame R hr)).α

theorem optimizers (c : Deck) (hv : 0 < V) (hn : 1 ≤ n)
    (hp : 247*V*best n/396 ≤ c.P^2) (ha : best n ∈ prices n) :
    ∃ U, qualifies c V U ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
        (R : X ≃ₗᵢ[ℂ] X) (r : ℕ) (h : Module.finrank ℂ X = r), 1 ≤ r →
        ∀ i, 1 ≤ i → index r i = n → V*(model c R h).level U i = best n := by
  obtain ⟨U,hu,h⟩ := simultaneous c hv hn hp ha
  refine ⟨U,hu,?_⟩
  intro X _ _ _ R r hr h₀
  exact h r h₀ (Classical.choice (frame R hr)).α

end FlatContainers.Plane.Roll.Aperture
#print axioms FlatContainers.Plane.Roll.Aperture.square_optimal
#print axioms FlatContainers.Plane.Roll.Aperture.operators
#print axioms FlatContainers.Plane.Roll.Aperture.optimizers
