import OMAStatements.S_mo_474584
import Mathlib

-- Problem: mo-474584
-- Upstream: https://mathoverflow.net/questions/474584
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474584.main) := by
  rintro ⟨V, _, _, ⟨e⟩⟩
  have h := e.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct,
    Module.finrank_prod, Module.finrank_self] at h
  generalize Module.finrank ℚ V = n at h
  by_cases hn : n ≤ 1
  · interval_cases n <;> norm_num at h
  · have hl : 2 ≤ n := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul hl hl) hl
    omega
