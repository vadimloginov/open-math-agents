import OMAStatements.S_mo_26119
import Mathlib

-- Problem: mo-26119
-- Upstream: https://mathoverflow.net/questions/26119
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_26119.main := by
  intro α _ _ _ K f hf
  exact ⟨ContractingWith.fixedPoint f hf, ContractingWith.fixedPoint_isFixedPt hf,
    fun y hy => hf.fixedPoint_unique hy⟩
