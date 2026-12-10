import OMAStatements.S_mo_27971
import Mathlib

-- Problem: mo-27971
-- Upstream: https://mathoverflow.net/questions/27971
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_27971.main := by
  intro R _
  refine ⟨Module.toAddMonoidEnd R R, fun a b h => ?_⟩
  have := DFunLike.congr_fun h 1
  have e : ∀ r : R, (Module.toAddMonoidEnd R R r) 1 = r := fun r => by
    change r • (1 : R) = r
    exact smul_eq_mul r 1 ▸ mul_one r
  rw [e, e] at this
  exact this
