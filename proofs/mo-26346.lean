import OMAStatements.S_mo_26346
import Mathlib

-- Problem: mo-26346
-- Upstream: https://mathoverflow.net/questions/26346
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_26346.main := by
  intro v f k h hf
  have hk : (0:ℝ) < (k:ℝ) + 2 := by positivity
  rw [div_lt_one hk]
  have : v < k + 2 := by omega
  exact_mod_cast this
