import OMAStatements.S_mo_235929
import Mathlib

-- Problem: mo-235929
-- Upstream: https://mathoverflow.net/questions/235929
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_235929.main := by
  intro p hp a
  exact ZMod.pow_card a
