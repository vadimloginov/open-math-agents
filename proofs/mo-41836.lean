import OMAStatements.S_mo_41836
import Mathlib

-- Problem: mo-41836
-- Upstream: https://mathoverflow.net/questions/41836
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_41836.main := by
  intro R M _ _ _ I N hN hIN hIjac
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I N hN hIN hIjac
