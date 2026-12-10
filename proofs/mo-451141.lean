import OMAStatements.S_mo_451141
import Mathlib

-- Problem: mo-451141
-- Upstream: https://mathoverflow.net/questions/451141
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_451141.main := by
  intro ι s f g p hp
  exact Real.Lp_add_le s f g hp
