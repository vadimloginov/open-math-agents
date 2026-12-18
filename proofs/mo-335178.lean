import OMAStatements.S_mo_335178
import Mathlib

-- Problem: mo-335178
-- Upstream: https://mathoverflow.net/questions/335178
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_335178.main := by
  intro ι f c
  exact convex_iInter fun i => convex_halfSpace_le (f i).isLinear (c i)
