import OMAStatements.S_mo_139101
import Mathlib

-- Problem: mo-139101
-- Upstream: https://mathoverflow.net/questions/139101
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter OMA.S_mo_139101
open scoped Topology RestrictedProduct

namespace OMA.Aux139101

universe v

theorem forward {G : Type v} [Group G] [TopologicalSpace G]
    (hG : HasSeparatingRepresentations G) : ScalarCriterion G := by
  intro g hg
  obtain ⟨H, i1, i2, i3, π, hc, hn, hne⟩ := hG g hg
  have hv : ∃ v, π g v ≠ v := by
    by_contra h
    apply hne
    ext v
    by_contra h'
    exact h ⟨v, h'⟩
  obtain ⟨v, hv⟩ := hv
  let a : MonoidAlgebra ℂ G →ₐ[ℂ] (H →L[ℂ] H) := MonoidAlgebra.lift ℂ _ _ π
  have ha : ∀ h, a (delta h) = π h := fun h => MonoidAlgebra.lift_of _ _
  have hinner : ∀ h x y, inner ℂ (π h x) (π h y) = inner ℂ x y := fun h x y =>
    LinearIsometry.inner_map_map (⟨(π h).toLinearMap, hn h⟩ : H →ₗᵢ[ℂ] H) x y
  refine ⟨{ inner := fun x y => inner ℂ (a x v) (a y v)
            conj_inner_symm := fun x y => inner_conj_symm _ _
            re_inner_nonneg := fun x => inner_self_nonneg
            add_left := fun x y z => by simp [inner_add_left]
            smul_left := fun x y r => by simp [mul_comm] }, ?_, ?_, ?_⟩
  · intro h x y
    change inner ℂ (a (delta h * x) v) (a (delta h * y) v) = inner ℂ (a x v) (a y v)
    rw [map_mul, map_mul, ha]
    exact hinner _ _ _
  · intro ε hε
    have h1 : ∀ᶠ h in 𝓝 (1 : G), dist (π h) (π 1) < ε :=
      (Metric.tendsto_nhds.1 (hc.tendsto 1)) ε hε
    filter_upwards [h1] with h hh x
    change (inner ℂ (a ((delta h - 1) * x) v) (a ((delta h - 1) * x) v)).re ≤
      ε ^ 2 * (inner ℂ (a x v) (a x v)).re
    have e : ∀ w : H, (inner ℂ w w).re = ‖w‖ ^ 2 := fun w => inner_self_eq_norm_sq (𝕜 := ℂ) w
    rw [e, e, ← mul_pow]
    have h2 : a ((delta h - 1) * x) v = (π h - π 1) (a x v) := by
      rw [map_mul, map_sub, ha, map_one, map_one]; rfl
    rw [h2]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine ((π h - π 1).le_opNorm _).trans ?_
    rw [dist_eq_norm] at hh
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  · change 0 < (inner ℂ (a (delta g - 1) v) (a (delta g - 1) v)).re
    have e : ∀ w : H, (inner ℂ w w).re = ‖w‖ ^ 2 := fun w => inner_self_eq_norm_sq (𝕜 := ℂ) w
    rw [e, map_sub, ha, map_one]
    have : (π g - 1) v ≠ 0 := by
      intro h
      exact hv (sub_eq_zero.1 h)
    positivity

open UniformSpace in
theorem complete_rep {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} [SeminormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : G →* (V →ₗ[ℂ] V)) (hT : ∀ h x, ‖T h x‖ = ‖x‖)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : G), ∀ x, ‖T h x - x‖ ≤ ε * ‖x‖)
    (g : G) (w : V) (hw : 0 < ‖T g w - w‖) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : G →* (H →L[ℂ] H)),
      Continuous π ∧ (∀ h v, ‖π h v‖ = ‖v‖) ∧ π g ≠ 1 := by
  let e : V →L[ℂ] Completion V := Completion.toComplL
  have hd : DenseRange e := Completion.denseRange_coe
  have hu : IsUniformInducing e := Completion.isUniformInducing_coe V
  let t : G → (V →L[ℂ] V) := fun h => (⟨T h, hT h⟩ : V →ₗᵢ[ℂ] V).toContinuousLinearMap
  let P : G → (Completion V →L[ℂ] Completion V) := fun h => (e.comp (t h)).extend e
  have hP : ∀ h x, P h (e x) = e (T h x) := fun h x =>
    ContinuousLinearMap.extend_eq _ hd hu x
  have hen : ∀ x, ‖e x‖ = ‖x‖ := fun x => Completion.norm_coe x
  let π : G →* (Completion V →L[ℂ] Completion V) :=
    { toFun := P
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        refine hd.induction_on (p := fun x => P 1 x = x) x
          (isClosed_eq (P 1).continuous continuous_id) ?_
        intro a
        rw [hP, map_one]; rfl
      map_mul' := fun h k => by
        apply ContinuousLinearMap.ext
        intro x
        refine hd.induction_on (p := fun x => P (h * k) x = P h (P k x)) x
          (isClosed_eq (P _).continuous ((P h).continuous.comp (P k).continuous)) ?_
        intro a
        rw [hP, hP, hP, map_mul]; rfl }
  refine ⟨Completion V, inferInstance, inferInstance, inferInstance, π, ?_, ?_, ?_⟩
  · apply continuous_of_continuousAt_one π
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc (ε / 2) (by positivity)] with h hh
    rw [dist_eq_norm, map_one]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_)
      (half_lt_self hε)
    intro x
    refine hd.induction_on (p := fun x => ‖P h x - x‖ ≤ ε / 2 * ‖x‖) x
      (isClosed_le (((P h).continuous.sub continuous_id).norm)
        (continuous_const.mul continuous_norm)) ?_
    intro a
    rw [hP, ← map_sub, hen, hen]
    exact hh a
  · intro h x
    refine hd.induction_on (p := fun x => ‖P h x‖ = ‖x‖) x
      (isClosed_eq (P h).continuous.norm continuous_norm) ?_
    intro a
    rw [hP, hen, hen, hT]
  · intro h
    have h1 : P g (e w) = e w := congrArg (fun f : Completion V →L[ℂ] Completion V => f (e w)) h
    rw [hP, ← sub_eq_zero, ← map_sub, ← norm_eq_zero, hen] at h1
    exact hw.ne' h1

theorem backward {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : ScalarCriterion G) : HasSeparatingRepresentations G := by
  intro g hg
  obtain ⟨B, h1, h2, h3⟩ := hG g hg
  letI s : SeminormedAddCommGroup (MonoidAlgebra ℂ G) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ B
  letI ip : InnerProductSpace ℂ (MonoidAlgebra ℂ G) := InnerProductSpace.ofCore B
  have hn : ∀ x : MonoidAlgebra ℂ G, ‖x‖ = √((B.inner x x).re) := fun x => rfl
  let T : G →* (MonoidAlgebra ℂ G →ₗ[ℂ] MonoidAlgebra ℂ G) :=
    { toFun := fun h => LinearMap.mulLeft ℂ (delta h)
      map_one' := by
        apply LinearMap.ext; intro x
        change delta 1 * x = x
        rw [delta, map_one, one_mul]
      map_mul' := fun h k => by
        apply LinearMap.ext; intro x
        change delta (h * k) * x = delta h * (delta k * x)
        rw [delta, map_mul, mul_assoc]; rfl }
  have hTa : ∀ h x, T h x = delta h * x := fun _ _ => rfl
  refine complete_rep T ?_ ?_ g 1 ?_
  · intro h x
    rw [hn, hn, hTa, h1]
  · intro ε hε
    filter_upwards [h2 ε hε] with h hh x
    have e1 : T h x - x = (delta h - 1) * x := by rw [hTa, sub_mul, one_mul]
    rw [e1, hn, hn]
    refine (Real.sqrt_le_sqrt (hh x)).trans ?_
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  · rw [hTa, mul_one, hn]
    exact Real.sqrt_pos.2 h3

def S3 : Type := Equiv.Perm (Fin 3)
instance : Group S3 := inferInstanceAs (Group (Equiv.Perm (Fin 3)))
instance : TopologicalSpace S3 := ⊥
instance : DiscreteTopology S3 := ⟨rfl⟩
instance : Finite S3 := inferInstanceAs (Finite (Equiv.Perm (Fin 3)))

def K : Subgroup S3 := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)

noncomputable def rho : S3 →* (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) where
  toFun s := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (show Equiv.Perm (Fin 3) from s)).toLinearIsometry.toContinuousLinearMap
  map_one' := by ext v i; rfl
  map_mul' s t := by ext v i; rfl

theorem rho_norm (s : S3) (v) : ‖rho s v‖ = ‖v‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (show Equiv.Perm (Fin 3) from s)).norm_map v

theorem rho_ne (s : S3) (hs : s ≠ 1) : rho s ≠ 1 := by
  intro h
  apply hs
  refine Equiv.ext (α := Fin 3) (β := Fin 3) fun a => ?_
  have h1 : rho s (EuclideanSpace.single a 1) = EuclideanSpace.single a 1 := by rw [h]; rfl
  have h2 : rho s (EuclideanSpace.single a 1) =
      EuclideanSpace.single ((show Equiv.Perm (Fin 3) from s) a) 1 :=
    LinearIsometryEquiv.piLpCongrLeft_single (p := 2) (𝕜 := ℂ) (E := ℂ)
      (show Equiv.Perm (Fin 3) from s) a 1
  rw [h2] at h1
  have h3 := congrArg (fun f : EuclideanSpace ℂ (Fin 3) =>
    f ((show Equiv.Perm (Fin 3) from s) a)) h1
  by_contra hne
  have hne' : (show Equiv.Perm (Fin 3) from s) a ≠ a := hne
  simp [hne'] at h3

abbrev Gp : Type := Πʳ _ : ℕ, [S3, K]

instance : Fact (∀ _ : ℕ, IsOpen ((K : Subgroup S3) : Set S3)) := ⟨fun _ => isOpen_discrete _⟩

theorem sep : HasSeparatingRepresentations Gp := by
  intro g hg
  have : ∃ n, g n ≠ 1 := by
    by_contra h
    apply hg
    ext n
    by_contra h'
    exact h ⟨n, h'⟩
  obtain ⟨n, hn⟩ := this
  let ev : Gp →* S3 := { toFun := fun f => f n, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨EuclideanSpace ℂ (Fin 3), inferInstance, inferInstance, inferInstance, rho.comp ev,
    ?_, fun h v => rho_norm _ v, rho_ne _ hn⟩
  exact (continuous_of_discreteTopology (f := rho)).comp (RestrictedProduct.continuous_eval n)

def s12 : S3 := Equiv.swap (1 : Fin 3) 2
def s01 : S3 := Equiv.swap (0 : Fin 3) 1
theorem s12_mem : s12 ∈ K := by
  change (Equiv.swap (1 : Fin 3) 2) 0 = 0
  decide
theorem conj_not_mem : s01 * s12 * s01⁻¹ ∉ K := by
  change ¬ ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 * (Equiv.swap (0 : Fin 3) 1)⁻¹) 0
    = 0)
  decide

theorem notSIN : ¬ HasSmallInvariantNeighborhoods Gp := by
  classical
  intro h
  let st : (ℕ → K) → Gp :=
    RestrictedProduct.structureMap (fun _ : ℕ => S3) (fun _ => (K : Set S3)) cofinite
  have hst : Topology.IsOpenEmbedding st := RestrictedProduct.isOpenEmbedding_structureMap
    (fun _ => isOpen_discrete _)
  have hst1 : st 1 = 1 := rfl
  have hU : Set.range st ∈ 𝓝 (1 : Gp) := hst.isOpen_range.mem_nhds ⟨1, hst1⟩
  obtain ⟨V, hV, hVU, hinv⟩ := h _ hU
  let k : ℕ → (ℕ → K) := fun n => Pi.mulSingle n ⟨s12, s12_mem⟩
  have hk : Tendsto k atTop (𝓝 1) := by
    rw [tendsto_pi_nhds]
    intro m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    exact (Pi.mulSingle_eq_of_ne (M := fun _ : ℕ => K) hn.ne _).symm
  have hk2 : Tendsto (fun n => st (k n)) atTop (𝓝 1) := by
    have := (hst.continuous.tendsto 1).comp hk
    rwa [hst1] at this
  obtain ⟨n, hn⟩ := (hk2.eventually hV).exists
  let c : Gp := RestrictedProduct.mulSingle (fun _ : ℕ => K) n s01
  obtain ⟨y, hy⟩ := hVU (hinv c _ hn)
  have h1 : (c * st (k n) * c⁻¹) n ∈ K := by
    rw [← hy]; exact (y n).2
  have hc : c n = s01 := RestrictedProduct.mulSingle_eq_same _ _ _
  have hs : st (k n) n = s12 := by
    change ((Pi.mulSingle n ⟨s12, s12_mem⟩ : ℕ → K) n : S3) = s12
    rw [Pi.mulSingle_eq_same]
  have h2 : (c * st (k n) * c⁻¹) n = c n * st (k n) n * (c n)⁻¹ := rfl
  rw [h2, hc, hs] at h1
  exact conj_not_mem h1

end OMA.Aux139101

theorem OMA.solution : type_of% @OMA.S_mo_139101.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ _ _
    exact ⟨OMA.Aux139101.forward, OMA.Aux139101.backward⟩
  · exact ⟨OMA.Aux139101.Gp, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, OMA.Aux139101.sep, OMA.Aux139101.notSIN⟩
