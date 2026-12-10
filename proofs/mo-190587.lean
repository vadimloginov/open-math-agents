import OMAStatements.S_mo_190587
import Mathlib

-- Problem: mo-190587
-- Upstream: https://mathoverflow.net/questions/190587
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_190587.main := fun f hf => f.isOpenMap hf
