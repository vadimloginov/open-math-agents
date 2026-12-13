import OMAStatements.S_mo_511814
import Mathlib

-- Problem: mo-511814
-- Upstream: https://mathoverflow.net/questions/511814
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_511814.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N _ _ f g
    exact g.norm_compContinuous_le f
  · intro M _
    ext g x
    rfl
  · intro L M N _ _ _ f₁ f₂
    ext g x
    rfl
