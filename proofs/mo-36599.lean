import OMAStatements.S_mo_36599
import Mathlib

-- Problem: mo-36599
-- Upstream: https://mathoverflow.net/questions/36599
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_36599.main := by
  intro E _ _ _ f
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, fun x => ?_, fun y hy => ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]
  · apply (InnerProductSpace.toDual ℝ E).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext x
    rw [InnerProductSpace.toDual_apply_apply, hy x]
