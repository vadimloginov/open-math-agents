import OMAStatements.S_mo_455658
import Mathlib

-- Problem: mo-455658
-- Upstream: https://mathoverflow.net/questions/455658
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_455658.main := by
  intro R K M N _ _ _ _ _ _ _ _ _ _ f hf
  have hi : Function.Injective (TensorProduct.mk R K M 1) := by
    apply (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors R) _).mpr
    intro c
    exact smul_right_injective M (nonZeroDivisors.ne_zero c.property)
  have hinj : Function.Injective f := by
    intro x y h
    apply hi
    apply hf
    exact congrArg (TensorProduct.mk R K N 1) h
  exact ⟨hinj, LinearMap.ker_eq_bot.mpr hinj⟩
