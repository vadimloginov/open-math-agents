import OMAStatements.S_mo_377107
import Mathlib

-- Problem: mo-377107
-- Upstream: https://mathoverflow.net/questions/377107
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_377107.main := by
  intro n _ K _ _ _
  exact ⟨⟨IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))⟩,
    IsCyclotomicExtension.isAbelianGalois {n} ℚ K⟩
