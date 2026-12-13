import OMAStatements.S_mo_380877
import Mathlib

-- Problem: mo-380877
-- Upstream: https://mathoverflow.net/questions/380877
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_380877.main := by
  intro F G _ _ _ h
  have : NeZero (Nat.card G : F) := ⟨by simpa only [Nat.card_eq_fintype_card] using h⟩
  infer_instance
