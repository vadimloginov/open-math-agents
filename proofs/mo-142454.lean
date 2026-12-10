import OMAStatements.S_mo_142454
import Mathlib

-- Problem: mo-142454
-- Upstream: https://mathoverflow.net/questions/142454
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_142454.main := by
  intro ι α _ _ t h
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp h
