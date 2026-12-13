import OMAStatements.S_mo_218146
import Mathlib

-- Problem: mo-218146
-- Upstream: https://mathoverflow.net/questions/218146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_218146.main := by
  intro C _ _
  exact ⟨CategoryTheory.Mon.equivLaxMonoidalFunctorPUnit⟩
