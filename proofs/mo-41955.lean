import OMAStatements.S_mo_41955
import Mathlib

-- Problem: mo-41955
-- Upstream: https://mathoverflow.net/questions/41955
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_41955.main := by
  intro G H _ _ φ
  exact ⟨QuotientGroup.quotientKerEquivRange φ⟩
