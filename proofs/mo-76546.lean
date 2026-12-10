import OMAStatements.S_mo_76546
import Mathlib

-- Problem: mo-76546
-- Upstream: https://mathoverflow.net/questions/76546
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_76546.main := by
  intro 𝕜 E _ _ _ p f
  exact exists_extension_norm_eq p f
