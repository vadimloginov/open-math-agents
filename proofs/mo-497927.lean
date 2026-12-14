import OMAStatements.S_mo_497927
import Mathlib

-- Problem: mo-497927
-- Upstream: https://mathoverflow.net/questions/497927
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_497927.main := by
  intro x hx
  exact Chebyshev.psi_le hx
