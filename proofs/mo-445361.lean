import OMAStatements.S_mo_445361
import Mathlib

-- Problem: mo-445361
-- Upstream: https://mathoverflow.net/questions/445361
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_445361.main := by
  intro X _ _ A h
  exact ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A h
