import OMAStatements.S_mo_54018
import Mathlib

-- Problem: mo-54018
-- Upstream: https://mathoverflow.net/questions/54018
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_54018.main := by
  intro p hp
  exact ZMod.wilsons_lemma p
