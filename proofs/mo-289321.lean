import OMAStatements.S_mo_289321
import Mathlib

-- Problem: mo-289321
-- Upstream: https://mathoverflow.net/questions/289321
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_289321.main := by
  intro R inst a x y
  refine ⟨?_, ?_, ?_⟩
  · simp [OMA.S_mo_289321.normFormDisc, OMA.S_mo_289321.coeffMatrix, Matrix.det_fin_two]
    ring
  · simp [OMA.S_mo_289321.normFormDisc, OMA.S_mo_289321.coeffMatrix, Matrix.det_fin_two]
    ring
  · intro g hg
    rw [Matrix.det_mul, hg, mul_one]
    rfl
