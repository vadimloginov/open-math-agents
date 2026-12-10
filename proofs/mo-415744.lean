import OMAStatements.S_mo_415744
import Mathlib

-- Problem: mo-415744
-- Upstream: https://mathoverflow.net/questions/415744
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_415744.main := by
  intro α _ _ _ K f hf
  exact ⟨hf.fixedPoint f, hf.fixedPoint_isFixedPt, fun _ hx => hf.fixedPoint_unique hx⟩
