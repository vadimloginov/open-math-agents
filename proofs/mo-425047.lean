import OMAStatements.S_mo_425047
import Mathlib

-- Problem: mo-425047
-- Upstream: https://mathoverflow.net/questions/425047
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_425047.main := fun p _ => ZMod.wilsons_lemma (p := p)
