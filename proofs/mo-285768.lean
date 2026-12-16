import OMAStatements.S_mo_285768
import Mathlib

-- Problem: mo-285768
-- Upstream: https://mathoverflow.net/questions/285768
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_285768.main := by
  intro X Y S f g _ _ _ _
  have : UniversallyClosed g := UniversallyClosed.of_comp_surjective f g
  constructor
  · exact {}
  · intro h
    exact f.surjective.connectedSpace f.continuous
