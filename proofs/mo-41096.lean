import OMAStatements.S_mo_41096
import Mathlib

-- Problem: mo-41096
-- Upstream: https://mathoverflow.net/questions/41096
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_41096.main := by
  exact Nat.exists_infinite_primes
