import OMAStatements.S_mo_374732
import Mathlib

-- Problem: mo-374732
-- Upstream: https://mathoverflow.net/questions/374732
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_374732.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
