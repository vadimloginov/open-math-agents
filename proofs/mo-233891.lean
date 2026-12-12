import OMAStatements.S_mo_233891
import Mathlib

-- Problem: mo-233891
-- Upstream: https://mathoverflow.net/questions/233891
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_233891.main := by
  constructor
  · intro K _
    exact ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance⟩
  · intro K L₁ L₂ _ _ _ _ _ _ _
    exact ⟨IsAlgClosure.equiv K L₁ L₂⟩
