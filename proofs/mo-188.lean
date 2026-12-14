import OMAStatements.S_mo_188
import Mathlib

-- Problem: mo-188
-- Upstream: https://mathoverflow.net/questions/188
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_188.main := by
  intro R _ n A P
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, pow_two]
  ac_rfl
