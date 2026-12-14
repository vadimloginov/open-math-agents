import OMAStatements.S_mo_107819
import Mathlib

-- Problem: mo-107819
-- Upstream: https://mathoverflow.net/questions/107819
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_107819.main := by
  intro R _ _ P _ _ _ _
  exact Module.free_of_flat_of_isLocalRing
