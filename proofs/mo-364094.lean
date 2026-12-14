import OMAStatements.S_mo_364094
import Mathlib

-- Problem: mo-364094
-- Upstream: https://mathoverflow.net/questions/364094
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_364094.main := by
  intro n G hG
  constructor
  · intro h
    have ht : G.IsTree := ⟨hG, h⟩
    simpa using (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  · intro h
    exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hG, by simpa using h⟩).isAcyclic
