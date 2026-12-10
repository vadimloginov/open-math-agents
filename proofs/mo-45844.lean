import OMAStatements.S_mo_45844
import Mathlib

-- Problem: mo-45844
-- Upstream: https://mathoverflow.net/questions/45844
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_45844.main := fun p f => exists_extension_norm_eq p f
