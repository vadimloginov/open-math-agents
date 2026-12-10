import OMAStatements.S_mo_239784
import Mathlib

-- Problem: mo-239784
-- Upstream: https://mathoverflow.net/questions/239784
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_239784.main := by
  intro a b
  exact ⟨Nat.gcdA a b, Nat.gcdB a b, Nat.gcd_eq_gcd_ab a b⟩
