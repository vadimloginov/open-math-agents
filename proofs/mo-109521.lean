import OMAStatements.S_mo_109521
import Mathlib

-- Problem: mo-109521
-- Upstream: https://mathoverflow.net/questions/109521
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_109521.main := by
  intro m hm
  exact transcendental_liouvilleNumber hm
