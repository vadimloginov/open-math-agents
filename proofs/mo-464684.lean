import OMAStatements.S_mo_464684
import Mathlib

-- Problem: mo-464684
-- Upstream: https://mathoverflow.net/questions/464684
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_464684.main := by
  intro f a b hab hfc hfI
  exact exists_deriv_eq_zero hab hfc hfI
