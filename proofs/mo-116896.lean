import OMAStatements.S_mo_116896
import Mathlib

-- Problem: mo-116896
-- Upstream: https://mathoverflow.net/questions/116896
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_116896.main := fun f hf hb z w => hf.apply_eq_apply_of_bounded hb z w
