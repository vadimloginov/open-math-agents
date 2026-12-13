import OMAStatements.S_mo_96405
import Mathlib

-- Problem: mo-96405
-- Upstream: https://mathoverflow.net/questions/96405
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_96405.main := by
  intro L P Q hL hP hQ h
  refine ⟨rfl, ?_⟩
  exact (hL.hasDerivAt.add (hQ.hasDerivAt.div hP.hasDerivAt h)).deriv.trans (by ring)
