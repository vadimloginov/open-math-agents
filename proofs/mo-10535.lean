import OMAStatements.S_mo_10535
import Mathlib

-- Problem: mo-10535
-- Upstream: https://mathoverflow.net/questions/10535
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_10535.main := fun f hf => Complex.exists_root hf
