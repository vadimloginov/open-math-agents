import OMAStatements.S_mo_93298
import Mathlib

-- Problem: mo-93298
-- Upstream: https://mathoverflow.net/questions/93298
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_93298.main := by
  intro X F s t h
  exact TopCat.Presheaf.section_ext F ⊤ s t fun x _ => congrFun h x
