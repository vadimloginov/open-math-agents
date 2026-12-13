import OMAStatements.S_mo_434052
import Mathlib

-- Problem: mo-434052
-- Upstream: https://mathoverflow.net/questions/434052
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_434052.main := by
  intro G X _ _ _ _ g
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X)]
  simp [Matrix.trace, Pi.single_apply, Finset.sum_boole, eq_comm]
