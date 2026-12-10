import OMAStatements.S_mo_207321
import Mathlib

-- Problem: mo-207321
-- Upstream: https://mathoverflow.net/questions/207321
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_207321.main := by
  rw [show 2 ^ 67 - 1 = 193707721 * 761838257287 by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)
