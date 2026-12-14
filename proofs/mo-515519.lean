import OMAStatements.S_mo_515519
import Mathlib

-- Problem: mo-515519
-- Upstream: https://mathoverflow.net/questions/515519
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_515519.main := by
  exact ⟨riemannZeta_two, riemannZeta_four⟩
