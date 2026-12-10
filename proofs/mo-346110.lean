import OMAStatements.S_mo_346110
import Mathlib

-- Problem: mo-346110
-- Upstream: https://mathoverflow.net/questions/346110
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_346110.main := by
  intro ι E _ _ s f hf t w p h₀ h₁ hp
  simpa only [smul_eq_mul] using hf.map_sum_le h₀ h₁ hp
