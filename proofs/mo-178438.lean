import OMAStatements.S_mo_178438
import Mathlib

-- Problem: mo-178438
-- Upstream: https://mathoverflow.net/questions/178438
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_178438.main := by
  intro X _ s f hs hn hf
  exact hs.exists_isMaxOn hn hf
