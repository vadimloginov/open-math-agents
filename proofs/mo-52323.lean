import OMAStatements.S_mo_52323
import Mathlib

-- Problem: mo-52323
-- Upstream: https://mathoverflow.net/questions/52323
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_52323.main := by
  refine ⟨?_, ?_, ⟨Equiv.swap 0 1, ?_⟩, ⟨Equiv.swap 0 1, ?_⟩, CartanMatrix.B_transpose⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> decide
