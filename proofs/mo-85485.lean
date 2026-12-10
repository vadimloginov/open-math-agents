import OMAStatements.S_mo_85485
import Mathlib

-- Problem: mo-85485
-- Upstream: https://mathoverflow.net/questions/85485
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_85485.main := by
  intro α _ f
  exact ⟨f.lfp, f.map_lfp, fun y hy => f.lfp_le_fixed hy⟩
