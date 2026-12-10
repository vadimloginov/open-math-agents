import OMAStatements.S_mo_95257
import Mathlib

-- Problem: mo-95257
-- Upstream: https://mathoverflow.net/questions/95257
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_95257.main := by
  intro X _ _ s t hs ht hd
  exact exists_continuous_zero_one_of_isClosed hs ht hd
