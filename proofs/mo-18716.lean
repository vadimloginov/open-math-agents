import OMAStatements.S_mo_18716
import Mathlib

-- Problem: mo-18716
-- Upstream: https://mathoverflow.net/questions/18716
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_18716.main := by
  intro p G _ _ _
  exact card_sylow_modEq_one p G
