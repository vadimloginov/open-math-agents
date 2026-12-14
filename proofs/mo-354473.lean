import OMAStatements.S_mo_354473
import Mathlib

-- Problem: mo-354473
-- Upstream: https://mathoverflow.net/questions/354473
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


theorem OMA.solution : type_of% @OMA.S_mo_354473.main := by
  constructor
  · intro G H _ _
    exact ⟨(SingleObj.mapHom G H).symm⟩
  · intro P Q _ _
    exact ⟨OrderHom.equivFunctor.symm⟩
