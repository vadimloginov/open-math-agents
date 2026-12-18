import OMAStatements.S_mo_158130
import Mathlib

-- Problem: mo-158130
-- Upstream: https://mathoverflow.net/questions/158130
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158130.main) := by
  intro h
  obtain ⟨φ, -, hne⟩ := h 1 0 one_ne_zero (by simp)
  exact hne (by rw [neg_zero])
