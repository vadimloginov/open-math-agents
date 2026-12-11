import OMAStatements.S_mo_103736
import Mathlib

-- Problem: mo-103736
-- Upstream: https://mathoverflow.net/questions/103736
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_103736.main := fun n hn => Nat.exists_prime_lt_and_le_two_mul n hn
