import OMAStatements.S_mo_97538
import Mathlib

-- Problem: mo-97538
-- Upstream: https://mathoverflow.net/questions/97538
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_97538.main := by
  intro R M _ _ _ I N hN hIN
  exact Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I N hN hIN
