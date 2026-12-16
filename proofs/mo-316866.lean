import OMAStatements.S_mo_316866
import Mathlib

-- Problem: mo-316866
-- Upstream: https://mathoverflow.net/questions/316866
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316866.main) := by
  intro h
  have key := h 1 (by decide) 1 1
    ⟨![(0, false), (1, true)], by
      intro a b hab
      revert a b
      decide +kernel⟩
    ⟨![(0, false), (1, true), (1, false)], by
      intro a b hab
      revert a b
      decide +kernel⟩ 2
    (by
      right
      intro i hi
      revert i
      decide +kernel)
    (by
      unfold OMA.S_mo_316866.InStage
      decide +kernel)
    (by
      unfold OMA.S_mo_316866.Nondegenerate
      decide +kernel)
    (by
      unfold OMA.S_mo_316866.Nondegenerate
      decide +kernel)
    (by
      unfold OMA.S_mo_316866.AppendedAt
      decide +kernel)
  exact absurd key.2 (by decide)
