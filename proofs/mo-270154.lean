import OMAStatements.S_mo_270154
import Mathlib

-- Problem: mo-270154
-- Upstream: https://mathoverflow.net/questions/270154
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_270154.main := by
  intro H _ _ D S a
  constructor
  · rw [add_mul, mul_add, add_sub_add_comm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    calc
      ‖S * a - a * S‖ ≤ ‖S * a‖ + ‖a * S‖ := norm_sub_le _ _
      _ ≤ ‖S‖ * ‖a‖ + ‖a‖ * ‖S‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖S‖ * ‖a‖ := by ring
  · intro hD hS t x y
    simp only [add_apply, smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hD, hS]
