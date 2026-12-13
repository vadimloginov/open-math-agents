import OMAStatements.S_mo_339031
import Mathlib

-- Problem: mo-339031
-- Upstream: https://mathoverflow.net/questions/339031
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_339031

theorem OMA.solution : type_of% @OMA.S_mo_339031.main := by
  intro G inst
  have dist (x y z : G) :
      conjOp x (conjOp y z) = conjOp (conjOp x y) (conjOp x z) := by
    unfold conjOp
    group
  refine ⟨?_, ?_, dist, ?_, ?_⟩
  · intro x
    simp [conjOp]
  · intro x
    refine Function.bijective_iff_has_inverse.mpr ⟨conjOp x⁻¹, ?_, ?_⟩
    all_goals
      intro y
      unfold conjOp
      group
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun p : G × G => (p.2, conjOp p.2⁻¹ p.1), ?_, ?_⟩
    all_goals
      rintro ⟨x, y⟩
      simp only [braidMap, conjOp, Prod.mk.injEq, true_and, and_true]
      group
  · rintro ⟨x, y, z⟩
    simp only [sigma1, sigma2, braidMap, ← dist]
