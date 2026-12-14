import OMAStatements.S_mo_271067
import Mathlib

-- Problem: mo-271067
-- Upstream: https://mathoverflow.net/questions/271067
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_271067.main := by
  intro n σ τ
  exact Equiv.Perm.isConj_iff_cycleType_eq
