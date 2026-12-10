import OMAStatements.S_mo_128587
import Mathlib

-- Problem: mo-128587
-- Upstream: https://mathoverflow.net/questions/128587
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_128587.main := by
  intro R _ I hI
  exact Ideal.exists_le_maximal I hI
