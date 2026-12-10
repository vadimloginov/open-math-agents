import OMAStatements.S_mo_301148
import Mathlib

-- Problem: mo-301148
-- Upstream: https://mathoverflow.net/questions/301148
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_301148.main := by
  intro 𝕜 E F ι _ _ _ _ _ _ g h
  exact banach_steinhaus (g := g) h
