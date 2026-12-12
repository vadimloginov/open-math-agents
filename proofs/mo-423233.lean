import OMAStatements.S_mo_423233
import Mathlib

-- Problem: mo-423233
-- Upstream: https://mathoverflow.net/questions/423233
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_423233.main := by
  intro R M _ _ _ _ _
  constructor
  · intro h
    apply Module.free_of_flat_of_isLocalRing
  · intro h
    infer_instance
