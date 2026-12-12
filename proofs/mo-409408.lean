import OMAStatements.S_mo_409408
import Mathlib

-- Problem: mo-409408
-- Upstream: https://mathoverflow.net/questions/409408
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_409408.main := by
  intro K L _ _ _ _ _
  exact IsGalois.card_aut_eq_finrank K L
