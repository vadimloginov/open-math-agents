import OMAStatements.S_mo_163640
import Mathlib

-- Problem: mo-163640
-- Upstream: https://mathoverflow.net/questions/163640
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_163640.main := by
  intro G _
  exact ⟨MulAction.toPermHom G G, MulAction.toPerm_injective⟩
