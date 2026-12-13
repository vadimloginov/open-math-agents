import OMAStatements.S_mo_164065
import Mathlib

-- Problem: mo-164065
-- Upstream: https://mathoverflow.net/questions/164065
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_164065.main := by
  intro A _ s hs h
  constructor
  intro I
  apply Ideal.fg_of_localizationSpan (I := I) (s : Set A) hs
  intro g
  let : IsNoetherianRing (Localization.Away g.val) := h g.val g.property
  exact IsNoetherian.noetherian _
