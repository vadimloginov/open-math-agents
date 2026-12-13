import OMAStatements.S_mo_324789
import Mathlib

-- Problem: mo-324789
-- Upstream: https://mathoverflow.net/questions/324789
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_324789.main := by
  intro k V _ _ _ _
  constructor
  · exact ⟨dualTensorHomEquiv k V V, fun _ _ _ => rfl⟩
  · apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    simp only [Module.End, Module.Dual, Module.finrank_tensorProduct,
      Module.finrank_linearMap, Module.finrank_self, mul_one]
