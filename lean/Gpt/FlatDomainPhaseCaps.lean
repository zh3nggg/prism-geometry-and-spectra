import Gpt.FlatDomainPhaseBook
import Mathlib.Data.Finset.Max

/-!
Finite comparisons of concave powers. A signed finite sum is nonnegative on every
increasing concave function vanishing at zero if it is nonnegative on every cap.
For strictly increasing tests we keep the positive least slope on the support.
This avoids any integrability condition at a level or a multiplicity.
-/
noncomputable section
namespace FlatContainers.Phase
open Real Finset
open Set (Icc)

def Supported (D : FormSum) (T : Finset ℝ) :=
  ∀ f g : ℝ → ℝ, f 0 = g 0 → (∀ x ∈ T, f x = g x) → D f = D g

def Cuts (D : FormSum) (E : ℝ) :=
  ∀ c ∈ Icc 0 E, 0 ≤ D (fun x => min x c)

def Down (f : ℝ → ℝ) (E : ℝ) :=
  ∀ {x y z : ℝ}, 0 ≤ x → x < y → y < z → z ≤ E →
    (f z-f y)/(z-y) ≤ (f y-f x)/(y-x)

def chop (D : FormSum) (b : ℝ) : FormSum where
  toFun f := D (fun x => f (min x b))
  map_add' f g := map_add D (fun x => f (min x b)) (fun x => g (min x b))
  map_smul' t f := map_smul D t (fun x => f (min x b))

variable {T : Finset ℝ} {D : FormSum} {f : ℝ → ℝ} {b E m : ℝ}

lemma chop_apply (D : FormSum) (b : ℝ) (f : ℝ → ℝ) :
    chop D b f = D (fun x => f (min x b)) := rfl

lemma Cuts.chop (hd : Cuts D E) (hb : 0 ≤ b) : Cuts (chop D b) E := by
  intro c hc
  rw [chop_apply]
  simp only [min_assoc]
  exact hd _ ⟨le_min hb hc.1,(min_le_right _ _).trans hc.2⟩

lemma slope_peel (he : 0 ≤ E) (hf : f 0 = 0) (hd : Down f E)
    (ht : ∀ x ∈ T, 0 < x ∧ x ≤ E) (hs : Supported D T) (hc : Cuts D E)
    (hm : ∀ x ∈ T, ∀ y ∈ insert (0:ℝ) T, y < x → m ≤ (f x-f y)/(x-y)) :
    m * D id ≤ D f := by
  induction T using Finset.induction_on_max generalizing D m with
  | empty =>
    have hz (g : ℝ → ℝ) (hg : g 0 = 0) : D g = 0 :=
      (hs g 0 hg (by simp)).trans (map_zero D)
    rw [hz f hf,hz id rfl,mul_zero]
  | insert a T hl ih =>
    obtain ⟨ha,ha'⟩ := ht a (mem_insert_self _ _)
    have ht' : ∀ x ∈ T, 0 < x ∧ x ≤ E := fun x hx => ht x (mem_insert_of_mem hx)
    have hn : (insert (0:ℝ) T).Nonempty := ⟨0,mem_insert_self _ _⟩
    let b := (insert (0:ℝ) T).max' hn
    have hb : b ∈ insert (0:ℝ) T := max'_mem _ _
    have hb' : ∀ x ∈ T, x ≤ b := fun x hx => le_max' _ _ (mem_insert_of_mem hx)
    have hb0 : 0 ≤ b := le_max' _ _ (mem_insert_self _ _)
    have hab : b < a := (mem_insert.mp hb).elim (fun h => h.symm ▸ ha) (hl _)
    let r := (f a-f b)/(a-b)
    have hr : r*(a-b) = f a-f b := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    have hmr : m ≤ r := hm a (mem_insert_self _ _) b
      (by rw [insert_comm]; exact mem_insert_of_mem hb) hab
    have hs' : Supported (chop D b) T := by
      intro g h h₀ hh
      rw [chop_apply,chop_apply]
      apply hs
      · simpa only [min_eq_left hb0] using h₀
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · rw [min_eq_right hab.le]
        rcases mem_insert.mp hb with hi|hi
        · rwa [hi]
        exact hh _ hi
      · rw [min_eq_left (hb' _ hx)]
        exact hh _ hx
    have hm' : ∀ x ∈ T, ∀ y ∈ insert (0:ℝ) T, y < x → r ≤ (f x-f y)/(x-y) := by
      intro x hx y hy hyx
      have hy0 : 0 ≤ y := (mem_insert.mp hy).elim (fun h => h.ge) (fun h => (ht' _ h).1.le)
      rcases (hb' _ hx).eq_or_lt with h|h
      · rw [h] at hyx ⊢
        exact hd hy0 hyx hab ha'
      exact (hd (ht' _ hx).1.le h hab ha').trans (hd hy0 hyx h (hab.le.trans ha'))
    have hi := ih ht' hs' (hc.chop hb0) hm'
    have hlin : D (f-r • (id : ℝ → ℝ)) = chop D b (f-r • (id : ℝ → ℝ)) := by
      rw [chop_apply]
      apply hs
      · rw [min_eq_left hb0]
      intro x hx
      rcases mem_insert.mp hx with h|h
      · rw [h,min_eq_right hab.le]
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,id_eq]
        linarith
      · rw [min_eq_left (hb' _ h)]
    simp only [map_sub,map_smul,smul_eq_mul] at hlin
    have heq : D id = D (fun x => min x E) := by
      refine hs _ _ (min_eq_left he).symm fun x hx => (min_eq_left (ht _ hx).2).symm
    have h₀ : 0 ≤ D id := heq.symm ▸ hc E ⟨he,le_rfl⟩
    exact (mul_le_mul_of_nonneg_right hmr h₀).trans (by linarith only [hi,hlin])

theorem from_caps (he : 0 ≤ E) (hf : f 0 = 0) (hd : Down f E)
    (hu : StrictMonoOn f (Icc 0 E)) (ht : ∀ x ∈ T, x ∈ Icc 0 E)
    (hs : Supported D T) (hc : Cuts D E) :
    ∃ m : ℝ, 0 < m ∧ m * D id ≤ D f := by
  let S := T.filter (0 < ·)
  have ht' : ∀ x ∈ S, 0 < x ∧ x ≤ E :=
    fun x hx => ⟨(mem_filter.mp hx).2,(ht _ (mem_filter.mp hx).1).2⟩
  have hs' : Supported D S := by
    intro g h h₀ hh
    refine hs g h h₀ fun x hx => ?_
    rcases (ht x hx).1.eq_or_lt with rfl|hi
    · exact h₀
    exact hh _ (mem_filter.mpr ⟨hx,hi⟩)
  let A := (S ×ˢ (insert (0:ℝ) S)).filter (fun z => z.2 < z.1)
  let p (z : ℝ × ℝ) := (f z.1-f z.2)/(z.1-z.2)
  have hp (z) (hz : z ∈ A) : 0 < p z := by
    obtain ⟨hl,hy⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hl
    have ha' := ht _ (mem_filter.mp ha).1
    have hb' : z.2 ∈ Icc 0 E := by
      rcases mem_insert.mp hb with h|h
      · rw [h]; exact ⟨le_rfl,he⟩
      exact ht _ (mem_filter.mp h).1
    exact div_pos (sub_pos.mpr (hu hb' ha' hy)) (sub_pos.mpr hy)
  obtain ⟨m,hm,hl⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ A, m ≤ p z := by
    rcases A.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨z,hz,hz'⟩ := exists_min_image A p h
    exact ⟨_,hp _ hz,hz'⟩
  exact ⟨m,hm,slope_peel he hf hd ht' hs' hc fun x hx y hy h =>
    hl (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩)⟩

def flip (D : FormSum) (E : ℝ) : FormSum where
  toFun f := D (fun x => f E - f (E-x))
  map_add' f g := by
    rw [← map_add]
    apply congrArg D
    ext x
    simp only [Pi.add_apply]
    ring
  map_smul' t f := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg D
    ext x
    simp [mul_sub]

lemma flip_act (D : FormSum) (E : ℝ) (f : ℝ → ℝ) :
    flip D E f = D (fun x => f E-f (E-x)) := rfl

theorem from_tails (he : 0 ≤ E) (ht : ∀ x ∈ T, x ∈ Icc 0 E) (hs : Supported D T)
    (hc : ∀ c ∈ Icc 0 E, 0 ≤ D (fun x => max (x-c) 0))
    (hD : 0 < D id) {s : ℝ} (h : 1 ≤ s) : 0 < D (fun x => x ^ s) := by
  let f (x : ℝ) := E ^ s - (E-x) ^ s
  have hf : f 0 = 0 := by simp [f]
  have hu : StrictMonoOn f (Icc 0 E) :=
    fun x _ y hy hxy => sub_lt_sub_left (Real.rpow_lt_rpow (sub_nonneg.mpr hy.2)
      (sub_lt_sub_left hxy _) (one_pos.trans_le h)) _
  have hd : Down f E := by
    intro x y z hx hxy hyz hz
    have ht₀ := (convexOn_rpow h).slope_mono_adjacent
      (show E-z ∈ Set.Ici 0 from sub_nonneg.mpr hz)
      (show E-x ∈ Set.Ici 0 from sub_nonneg.mpr ((hxy.trans hyz).le.trans hz))
      (sub_lt_sub_left hyz _) (sub_lt_sub_left hxy _)
    unfold f
    simp only [sub_sub_sub_cancel_left] at ht₀ ⊢
    exact ht₀
  let S := insert E (T.image (E-·))
  have hs' : Supported (flip D E) S := by
    intro g h _ hh
    exact hs _ _ (by simp) fun x hx => by
      rw [hh E (mem_insert_self _ _),hh (E-x) (mem_insert_of_mem (mem_image_of_mem _ hx))]
  have ht' : ∀ x ∈ S, x ∈ Icc 0 E := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · rw [h]; exact ⟨he,le_rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨sub_nonneg.mpr (ht _ hy).2,sub_le_self _ (ht _ hy).1⟩
  have hc' : Cuts (flip D E) E := by
    intro c hi
    rw [flip_act]
    have eq : (fun x => min E c - min (E-x) c) = (fun x => max (x-(E-c)) 0) := by
      ext x
      rw [min_eq_right hi.2]
      rcases le_total (E-x) c with h|h
      · rw [min_eq_left h,max_eq_left (by linarith)]; ring
      · rw [min_eq_right h,max_eq_right (by linarith),sub_self]
    rw [eq]
    exact hc _ ⟨sub_nonneg.mpr hi.2,sub_le_self _ hi.1⟩
  obtain ⟨m,hm,hf'⟩ := from_caps he hf hd hu ht' hs' hc'
  have heq : flip D E f = D (fun x => x ^ s) := by
    rw [flip_act]
    apply hs
    · simp [Real.zero_rpow (one_pos.trans_le h).ne']
    intro x _
    simp [f,Real.zero_rpow (one_pos.trans_le h).ne']
  have hi : flip D E id = D id := by simp [flip_act,Function.id_def]
  rw [hi,heq] at hf'
  exact (mul_pos hm hD).trans_le hf'

end FlatContainers.Phase

