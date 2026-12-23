import OMAStatements.S_mo_184965
import Mathlib
-- ID: mo-184965
-- UTC: 2026-12-23T05:36:07Z
-- Source: 12af33676d4e0f349d6161f6df2b57d3ccdeabc6
-- Model: GPT-6
-- This excludes dimension one for the second manifold. Rigidity for
-- dimensions at least two under the given group isomorphism remains open here.
open Bundle Manifold Set OMA.S_mo_184965
open scoped Manifold ContDiff

theorem OMA.partial_1 {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (E n) (fun x : M => TangentSpace (𝓡 n) x))
    (h : IsNegEinstein g) (x : M) (y : E n) (hy : y ∈ (extChartAt (𝓡 n) x).target)
    (i : Fin n) : ricci (chartMetric g x) y i i < 0 := by
  obtain ⟨lam, hl, he⟩ := h
  rw [he x y hy, Matrix.smul_apply, smul_eq_mul]
  apply mul_neg_of_neg_of_pos hl
  unfold chartMetric
  dsimp only [Matrix.of_apply]
  apply g.toRiemannianMetric.pos
  have hc := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hc
  intro hz
  let v : TangentSpace (𝓡 n) y := EuclideanSpace.single i (1 : ℝ)
  have hv := DFunLike.congr_fun hc v
  rw [ContinuousLinearMap.comp_apply] at hv
  change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y v = 0 at hz
  rw [hz, map_zero] at hv
  have hv0 : (0 : E n) = EuclideanSpace.single i (1 : ℝ) := hv
  have hi := congrArg (fun w : E n => w i) hv0
  simp at hi

theorem OMA.partial_2 {M : Type} [TopologicalSpace M] [Nonempty M]
    [ChartedSpace (E 1) M] [IsManifold (𝓡 1) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (E 1) (fun x : M => TangentSpace (𝓡 1) x)) :
    ¬ IsNegEinstein g := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  have hn := OMA.partial_1 g h x _ (mem_extChartAt_target (I := 𝓡 1) x) 0
  simp [ricci] at hn
