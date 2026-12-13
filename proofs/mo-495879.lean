import OMAStatements.S_mo_495879
import Mathlib

-- Problem: mo-495879
-- Upstream: https://mathoverflow.net/questions/495879
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_495879.main := by
  intro p G X _ _ _ hp hG
  let : Fact p.Prime := ⟨hp⟩
  exact hG.card_modEq_card_fixedPoints X
