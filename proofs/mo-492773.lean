import OMAStatements.S_mo_492773
import Mathlib

-- Problem: mo-492773
-- Upstream: https://mathoverflow.net/questions/492773
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_492773.main := by
  intro R _ n A
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold OMA.S_mo_492773.minor2
    ring
  · intro g i j
    simp only [OMA.S_mo_492773.minor2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · intro i j k l
    unfold OMA.S_mo_492773.minor2
    ring
