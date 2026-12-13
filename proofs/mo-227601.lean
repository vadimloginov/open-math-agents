import OMAStatements.S_mo_227601
import Mathlib

-- Problem: mo-227601
-- Upstream: https://mathoverflow.net/questions/227601
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_227601.main := by
  refine ⟨Cardinal.cantor, fun _ _ h => Cardinal.power_le_power_left two_ne_zero h, ?_⟩
  intro κ hκ
  exact ⟨Cardinal.lt_power_cof_ord hκ, Cardinal.lt_cof_ord_power hκ Cardinal.one_lt_two⟩
