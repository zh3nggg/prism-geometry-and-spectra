import Gpt.FlatDomainSobRestrict
import Gpt.FlatDomainSobFirst

/-!
Orthogonal addition in both mass and energy, and actual decomposition
of every graph vector on the union of two disjoint open sets.
-/
noncomputable section
namespace FlatContainers.Plane.Dirichlet
open Real MeasureTheory Set Filter Variational Sob
open scoped ENNReal Pointwise Topology InnerProductSpace

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

variable {U V : Region} {j n : ℕ} {a t : ℝ}

lemma grad_support (u : Domain U) (i : Fin 2) :
    ∀ᵐ x ∂volume, x ∉ U → G U u i x = 0 := by
  obtain ⟨p,hp,hlim⟩ := mem_closure_iff_seq_limit.mp
    (show (u.val,G U u) ∈ closure (test ℂ volume axes U : Set (Pair ℂ volume 2))
      from grad_mem u)
  have he (m : ℕ) : ∀ᵐ x ∂volume, x ∉ U → (p m).2 i x = 0 := by
    obtain ⟨f,_,_,hs,_,hg⟩ := hp m
    filter_upwards [hg i] with x hx h'
    have hh : f =ᶠ[𝓝 x] fun _ => 0 := by
      have hn : x ∉ tsupport f := fun ha => h' (hs ha)
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hx,D,hh.fderiv_eq,fderiv_const_apply]
    rfl
  have hc : Continuous (fun q : Pair ℂ (volume : Measure Point) 2 => q.2 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  have hl : Tendsto (fun m => (p m).2 i) atTop (𝓝 (G U u i)) :=
    (hc.tendsto _).comp hlim
  obtain ⟨r,_,hr⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  filter_upwards [hr,ae_all_iff.mpr he] with x hx hz hu
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr
    (fun m => (hz (r m) hu).symm))

lemma orthogonal {u v : H} (hd : Disjoint U V)
    (hu : ∀ᵐ x ∂volume, x ∉ U → u x = 0) (hv : ∀ᵐ x ∂volume, x ∉ V → v x = 0) :
    ⟪u,v⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu,hv] with x hx hy
  by_cases hh : x ∈ U
  · rw [hy (fun hv => disjoint_left.mp hd hh hv),inner_zero_right]
    rfl
  · rw [hx hh,inner_zero_left]
    rfl

lemma grad_orthogonal (hd : Disjoint U V) (u : Domain U) (v : Domain V) :
    ⟪G U u,G V v⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun i _ => orthogonal hd (grad_support u i) (grad_support v i)

def includeVec (h : U ⊆ V) : Domain U →ₗ[ℂ] Domain V :=
  Submodule.inclusion (H10_mono h)

def merge (U V : Region) : Domain U × Domain V →ₗ[ℂ] Domain (U ∪ V) :=
  (includeVec subset_union_left).coprod (includeVec subset_union_right)

lemma mass_add (hd : Disjoint U V) (u : Domain U) (v : Domain V) :
    ‖merge U V (u,v)‖^2 = ‖u‖^2 + ‖v‖^2 := by
  change ‖u.val + v.val‖^2 = ‖u.val‖^2 + ‖v.val‖^2
  rw [norm_add_sq (𝕜 := ℂ),orthogonal hd (Sob.support u.property) (Sob.support v.property)]
  simp

lemma merge_grad (u : Domain U) (v : Domain V) :
    G (U ∪ V) (merge U V (u,v)) = G U u + G V v := by
  have he : G (U ∪ V) (includeVec subset_union_left u) = G U u :=
    grad_restrict subset_union_left u
  have he' : G (U ∪ V) (includeVec subset_union_right v) = G V v :=
    grad_restrict subset_union_right v
  exact (map_add (G (U ∪ V)) (includeVec subset_union_left u)
    (includeVec subset_union_right v)).trans (congrArg₂ (· + ·) he he')

lemma pythagorean {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {x y : X} (h : ⟪x,y⟫_ℂ = 0) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ),h]
  simp

lemma energy_add (hd : Disjoint U V) (u : Domain U) (v : Domain V) :
    ‖G (U ∪ V) (merge U V (u,v))‖^2 = ‖G U u‖^2 + ‖G V v‖^2 :=
  (congrArg (fun w : K => ‖w‖^2) (merge_grad u v)).trans
    (pythagorean (grad_orthogonal hd u v))

def left (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) :
    Domain (U ∪ V) →ₗ[ℂ] Domain U :=
  (((Summand.coefficient hu).mul ℂ).toLinearMap.comp (Domain (U ∪ V)).subtype).codRestrict _
    (fun u => Summand.allowed hu hv hd u.property)

def right (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) :
    Domain (U ∪ V) →ₗ[ℂ] Domain V :=
  (((Summand.coefficient hv).mul ℂ).toLinearMap.comp (Domain (U ∪ V)).subtype).codRestrict _
    (fun u => Summand.allowed hv hu hd.symm
      (show u.val ∈ Domain (V ∪ U) by rw [union_comm]; exact u.property))

lemma decompose (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) (u : Domain (U ∪ V)) :
    merge U V (left hu hv hd u,right hu hv hd u) = u := by
  apply Subtype.ext
  change (Summand.coefficient hu).mul ℂ u.val + (Summand.coefficient hv).mul ℂ u.val = u.val
  apply Lp.ext
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [(Summand.coefficient hu).act u.val,(Summand.coefficient hv).act u.val,
    Sob.support u.property] with x hx hy hz
  rw [Pi.add_apply,hx,hy]
  by_cases ha : x ∈ U
  · have hb : x ∉ V := fun hv => disjoint_left.mp hd ha hv
    simp [Summand.mask,ha,hb]
  by_cases hb : x ∈ V
  · simp [Summand.mask,ha,hb]
  · simp [hz (by simp [ha,hb]),Summand.mask,ha,hb]

end FlatContainers.Plane.Dirichlet
#print axioms FlatContainers.Plane.Dirichlet.decompose
#print axioms FlatContainers.Plane.Dirichlet.energy_add
