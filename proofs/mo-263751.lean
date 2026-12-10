import OMAStatements.S_mo_263751
import Mathlib

-- Problem: mo-263751
-- Upstream: https://mathoverflow.net/questions/263751
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_263751.main := by
  intro α β _ _ f h
  exact Fintype.exists_ne_map_eq_of_card_lt f h
