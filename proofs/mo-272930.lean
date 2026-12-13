import OMAStatements.S_mo_272930
import Mathlib

-- Problem: mo-272930
-- Upstream: https://mathoverflow.net/questions/272930
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_272930.main := by
  intro G _ _ _ μ _ f hf hc p
  exact hf.memLp_of_hasCompactSupport hc
