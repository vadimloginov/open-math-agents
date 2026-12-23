import OMAStatements.S_mo_264140
import Mathlib

-- ID: mo-264140
-- UTC: 2026-12-23T01:35:29Z
-- SHA: d2656e7b47fff27a9f5dbf8e018a039921e26b10
-- Model: GPT-6
-- A necessary condition for a lift. A counterexample would follow from a
-- manifold as in the question where every immersion violates this condition.
open Manifold
open scoped ContDiff

theorem OMA.partial_1 (n : ℕ) (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M → EuclideanSpace ℝ (Fin (2 * n)))
    (he : IsSmoothEmbedding (𝓡 n) (𝓡 (2 * n)) ∞ e)
    (P : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n - 1)))
    (hp : Function.Surjective P)
    (D : Set (M × M)) (hc : IsPreconnected D)
    (hd : ∀ q ∈ D, q.1 ≠ q.2 ∧ P (e q.1) = P (e q.2))
    (x y : M) (hxy : (x,y) ∈ D) : (y,x) ∉ D := by
  intro hyx
  let K := LinearMap.ker P.toLinearMap
  have hk : Module.finrank ℝ K = 1 := by
    have h := P.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp, finrank_top, finrank_euclideanSpace,
      finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at h
    change Module.finrank ℝ (LinearMap.ker P.toLinearMap) = 1
    omega
  obtain ⟨v,hv,span⟩ := finrank_eq_one_iff'.mp hk
  have hv' : (v : EuclideanSpace ℝ (Fin (2*n))) ≠ 0 :=
    fun h => hv (Subtype.ext h)
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hv')
  let f : M × M → ℝ := fun q => l (e q.1)
  let g : M × M → ℝ := fun q => l (e q.2)
  have hf : Continuous f := l.continuous.comp (he.isEmbedding.continuous.comp continuous_fst)
  have hg : Continuous g := l.continuous.comp (he.isEmbedding.continuous.comp continuous_snd)
  have hit : ∃ q ∈ D, f q = g q := by
    rcases le_total (l (e x)) (l (e y)) with h|h
    · exact hc.intermediate_value₂ hxy hyx hf.continuousOn hg.continuousOn h h
    · exact hc.intermediate_value₂ hyx hxy hf.continuousOn hg.continuousOn h h
  obtain ⟨q,hq,eq⟩ := hit
  obtain ⟨hne,heq⟩ := hd q hq
  have mem : e q.1 - e q.2 ∈ K := by
    change P (e q.1 - e q.2) = 0
    rw [map_sub, heq, sub_self]
  obtain ⟨c,hs⟩ := span ⟨_,mem⟩
  have hs' : c • v.val = e q.1 - e q.2 := congrArg Subtype.val hs
  have hz : l (c • v.val) = 0 := by
    rw [hs', map_sub, sub_eq_zero]
    exact eq
  rw [map_smul, smul_eq_mul, hl] at hz
  have cz := (mul_eq_zero.mp hz).resolve_right (norm_ne_zero_iff.mpr hv')
  rw [cz, zero_smul] at hs'
  exact hne (he.isEmbedding.injective (sub_eq_zero.mp hs'.symm))
