import OMAStatements.S_mo_315345
import Mathlib

-- Problem: mo-315345
-- Upstream: https://mathoverflow.net/questions/315345
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_315345.main := by
  intro K _ _ h
  exact NumberField.abs_discr_gt_two h
