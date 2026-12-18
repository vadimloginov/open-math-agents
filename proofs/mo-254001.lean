import OMAStatements.S_mo_254001
import Mathlib

-- Problem: mo-254001
-- Upstream: https://mathoverflow.net/questions/254001
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_254001.main := by
  intro G _ H
  exact Subgroup.range_subtype H
