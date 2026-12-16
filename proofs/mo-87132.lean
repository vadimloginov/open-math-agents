import OMAStatements.S_mo_87132
import Mathlib

-- Problem: mo-87132
-- Upstream: https://mathoverflow.net/questions/87132
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_87132.main := by
  intro k _ V _ _ _ Z B h
  obtain ⟨e⟩ := h
  have f := (TensorProduct.lid (Polynomial k) (Polynomial k)).restrictScalars k
  exact Polynomial.not_finite (R := k) (Module.Finite.equiv (e.trans f))
