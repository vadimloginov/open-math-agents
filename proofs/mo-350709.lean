import OMAStatements.S_mo_350709
import Mathlib

-- Problem: mo-350709
-- Upstream: https://mathoverflow.net/questions/350709
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  intro n A P hA hP
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hP, Matrix.mul_assoc]
