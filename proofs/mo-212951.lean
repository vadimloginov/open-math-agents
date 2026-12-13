import OMAStatements.S_mo_212951
import Mathlib

-- Problem: mo-212951
-- Upstream: https://mathoverflow.net/questions/212951
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_212951.main := by
  constructor
  intro h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (0 : (1 : Fin 2) ⟶ 0))
