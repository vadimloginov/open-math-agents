import OMAStatements.S_mo_49259
import Mathlib

-- Problem: mo-49259
-- Upstream: https://mathoverflow.net/questions/49259
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_49259.main := fun R _ I J h => Ideal.mul_eq_inf_of_coprime h
