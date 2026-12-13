import OMAStatements.S_mo_495057
import Mathlib

-- Problem: mo-495057
-- Upstream: https://mathoverflow.net/questions/495057
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_495057.main := by
  intro M mem j extensionality embedding x y h
  apply extensionality x y
  intro z
  rw [embedding z x, embedding z y, h]
