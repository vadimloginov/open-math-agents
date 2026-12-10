import OMAStatements.S_mo_129666
import Mathlib

-- Problem: mo-129666
-- Upstream: https://mathoverflow.net/questions/129666
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_129666.main := by
  intro X _ _ f ho hd
  exact dense_iInter_of_isOpen_nat ho hd
