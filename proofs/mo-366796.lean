import OMAStatements.S_mo_366796
import Mathlib

-- Problem: mo-366796
-- Upstream: https://mathoverflow.net/questions/366796
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_366796.main := fun t h => (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp h
