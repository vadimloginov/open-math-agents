import OMAStatements.S_mo_184358
import Mathlib

-- Problem: mo-184358
-- Upstream: https://mathoverflow.net/questions/184358
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_184358.main := by
  intro f a b hab hc he
  exact exists_deriv_eq_zero hab hc he
