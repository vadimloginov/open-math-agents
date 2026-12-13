import OMAStatements.S_mo_177789
import Mathlib

-- Problem: mo-177789
-- Upstream: https://mathoverflow.net/questions/177789
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_177789.main := by
  intro n
  by_cases hn : n = 1
  · subst n
    simp [irreducible_iff]
  exact iff_of_true (X_pow_sub_X_sub_one_irreducible hn) hn
