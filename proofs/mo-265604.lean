import OMAStatements.S_mo_265604
import Mathlib

-- Problem: mo-265604
-- Upstream: https://mathoverflow.net/questions/265604
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_265604.main := by
  intro k A M _ _ _ _ _
  exact ⟨(Algebra.TensorProduct.liftEquiv (R := k) (S := k) (A := A)
    (B := Aᵐᵒᵖ) (C := Module.End k M)).symm, fun _ => rfl⟩
