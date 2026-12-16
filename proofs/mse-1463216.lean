import OMAStatements.S_mse_1463216
import Mathlib

-- Problem: mse-1463216
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mse_1463216.main := by
  intro D r b
  rcases r with _ | r <;> rcases b with _ | b
  · rw [OMA.S_mse_1463216.value]; simp
  · rw [OMA.S_mse_1463216.value]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    push_cast; ring
  · rw [OMA.S_mse_1463216.value]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    push_cast; ring
  · rw [OMA.S_mse_1463216.value]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    push_cast; ring
