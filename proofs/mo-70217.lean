import OMAStatements.S_mo_70217
import Mathlib

-- Problem: mo-70217
-- Upstream: https://mathoverflow.net/questions/70217
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_70217.main := by
  intro K _ _
  exact ⟨inferInstance, inferInstance⟩
