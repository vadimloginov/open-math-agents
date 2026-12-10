import OMAStatements.S_mo_457812
import Mathlib

-- Problem: mo-457812
-- Upstream: https://mathoverflow.net/questions/457812
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_457812.main := by
  intro f a b hab hc hd
  exact exists_deriv_eq_slope f hab hc hd
