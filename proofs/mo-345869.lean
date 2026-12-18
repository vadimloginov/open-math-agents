import OMAStatements.S_mo_345869
import Mathlib

-- Problem: mo-345869
-- Upstream: https://mathoverflow.net/questions/345869
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_345869.main := by
  intro f g hf hg x
  exact deriv_add (hf x) (hg x)
