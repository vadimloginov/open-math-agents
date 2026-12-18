import OMAStatements.S_mo_198471
import Mathlib

-- Problem: mo-198471
-- Upstream: https://mathoverflow.net/questions/198471
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_198471.main := by
  intro x a b h t ht
  exact le_trans h ht
