import OMAStatements.S_mo_460885
import Mathlib

-- Problem: mo-460885
-- Upstream: https://mathoverflow.net/questions/460885
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped CategoryTheory.Obj

theorem OMA.solution : type_of% @OMA.S_mo_460885.main := by
  intro C D _ _ _ _ L R adj _
  let := adj.rightAdjointLaxMonoidal
  refine ⟨⟨inferInstance⟩, ?_, ⟨inferInstance⟩⟩
  intro X _
  exact ⟨inferInstance⟩
