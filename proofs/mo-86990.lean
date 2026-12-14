import OMAStatements.S_mo_86990
import Mathlib

-- Problem: mo-86990
-- Upstream: https://mathoverflow.net/questions/86990
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_86990.main := by
  constructor
  · intro K _ _ _
    exact IsCyclotomicExtension.Rat.three_pid K
  · intro K _ _ _
    exact IsCyclotomicExtension.Rat.five_pid K
