import OMAStatements.S_mo_236113
import Mathlib

-- Problem: mo-236113
-- Upstream: https://mathoverflow.net/questions/236113
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_236113.main := by
  intro K _ _
  exact ⟨inferInstance, IsAlgClosed.splits, IsAlgClosed.exists_root⟩
