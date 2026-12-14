import OMAStatements.S_mo_266935
import Mathlib

-- Problem: mo-266935
-- Upstream: https://mathoverflow.net/questions/266935
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_266935.main := by
  intro s hs
  exact riemannZeta_ne_zero_of_one_le_re hs
