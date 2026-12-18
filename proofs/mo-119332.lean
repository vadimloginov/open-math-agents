import OMAStatements.S_mo_119332
import Mathlib

-- Problem: mo-119332
-- Upstream: https://mathoverflow.net/questions/119332
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_119332.main := by
  intro X Y Z _ _ _ f g hf hg
  exact ⟨hg.comp hf, hf.injective⟩
