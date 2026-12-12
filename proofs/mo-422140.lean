import OMAStatements.S_mo_422140
import Mathlib

-- Problem: mo-422140
-- Upstream: https://mathoverflow.net/questions/422140
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_422140.main := by
  intro C _ T hT
  refine ⟨⟨Over.equivalenceOfIsTerminal hT⟩, ?_⟩
  intro _ X Y f g
  rw [hT.hom_ext f (hT.from X), hT.hom_ext g (hT.from Y)]
  exact IsPullback.of_is_product' (prodIsProd X Y) hT
