import OMAStatements.S_mo_402240
import Mathlib

-- Problem: mo-402240
-- Upstream: https://mathoverflow.net/questions/402240
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_402240
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_402240.main := by
  intro n u hu
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  refine ⟨?_, ?_⟩
  · apply LinearMap.ext
    intro v
    simp [householder, inner_neg_left]
  have h : householder u = (ℝ ∙ u)ᗮ.reflection.toLinearMap := by
    apply LinearMap.ext
    intro v
    change v - (2 * inner ℝ u v) • u = (ℝ ∙ u)ᗮ.reflection v
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [hu, two_mul, add_smul, two_smul]
  rw [h]
  refine ⟨fun v => (ℝ ∙ u)ᗮ.reflection.norm_map v, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    exact (ℝ ∙ u)ᗮ.reflection_reflection v
  · rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hne, pow_one]
