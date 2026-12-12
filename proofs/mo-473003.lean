import OMAStatements.S_mo_473003
import Mathlib

-- Problem: mo-473003
-- Upstream: https://mathoverflow.net/questions/473003
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_473003

theorem OMA.solution : type_of% @OMA.S_mo_473003.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    simp only [matA, matB, matK, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_⟩
    · simp [← Real.exp_add]
    · nlinarith [Real.cosh_sq_sub_sinh_sq t]
    · nlinarith [Real.sin_sq_add_cos_sq t]
  · intro s t
    refine ⟨?_, ?_, ?_⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matA, matB, matK, Matrix.mul_apply, Fin.sum_univ_two,
          Real.exp_add, Real.cosh_add, Real.sinh_add, Real.cos_add,
          Real.sin_add] <;> ring
  · refine ⟨?_, ?_, ?_⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [genA, genB, genK, Matrix.mul_apply, Fin.sum_univ_two]
