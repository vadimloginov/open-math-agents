import OMAStatements.S_mo_93713
import Mathlib

-- Problem: mo-93713
-- Upstream: https://mathoverflow.net/questions/93713
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_93713.main := by
  intro X _ _ s t hs ht hd
  exact exists_continuous_zero_one_of_isClosed hs ht hd
