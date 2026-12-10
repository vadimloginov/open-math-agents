import OMAStatements.S_mo_42485
import Mathlib

-- Problem: mo-42485
-- Upstream: https://mathoverflow.net/questions/42485
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_42485.main := by
  intro α _ f
  exact ⟨f.lfp, f.map_lfp⟩
