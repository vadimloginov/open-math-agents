import OMAStatements.S_mo_436749
import Mathlib

-- Problem: mo-436749
-- Upstream: https://mathoverflow.net/questions/436749
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_436749.main := by
  intro f hf h0 h1
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf ⟨h0, h1⟩
  exact ⟨t, ht, hft⟩
