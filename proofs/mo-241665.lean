import OMAStatements.S_mo_241665
import Mathlib

-- Problem: mo-241665
-- Upstream: https://mathoverflow.net/questions/241665
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_241665.main := by
  intro M _ _ _
  exact ⟨Module.finrank ℤ M, ⟨(Module.finBasis ℤ M).equivFun.toAddEquiv⟩⟩
