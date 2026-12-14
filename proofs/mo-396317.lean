import OMAStatements.S_mo_396317
import Mathlib

-- Problem: mo-396317
-- Upstream: https://mathoverflow.net/questions/396317
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_396317.main := by
  intro G _ p _ h
  exact ⟨isCyclic_of_prime_card h, isSimpleGroup_of_prime_card h⟩
