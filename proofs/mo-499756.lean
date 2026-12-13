import OMAStatements.S_mo_499756
import Mathlib

-- Problem: mo-499756
-- Upstream: https://mathoverflow.net/questions/499756
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


open TensorProduct.AlgebraTensorModule

theorem OMA.solution : type_of% @OMA.S_mo_499756.main := by
  intro A B K L E
  intros
  refine ⟨(cancelBaseChange A B L L E).trans (cancelBaseChange A K L L E).symm, ?_⟩
  intro l b x
  rw [LinearEquiv.trans_apply, cancelBaseChange_tmul, cancelBaseChange_symm_tmul,
    Algebra.smul_def, mul_comm]
