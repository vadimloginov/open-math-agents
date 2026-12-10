import OMAStatements.S_mo_253059
import Mathlib

-- Problem: mo-253059
-- Upstream: https://mathoverflow.net/questions/253059
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_253059.main := by
  intro f a b y hab hf hy
  exact intermediate_value_Icc hab hf hy
