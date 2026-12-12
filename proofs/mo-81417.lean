import OMAStatements.S_mo_81417
import Mathlib

-- Problem: mo-81417
-- Upstream: https://mathoverflow.net/questions/81417
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_81417.main := by
  intro N hN
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hn]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hn]
  · intro a b c d hg
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] <;> simp <;> field_simp
    · simp [Matrix.det_fin_two] at hg ⊢
      linear_combination hg
    · exact dvd_mul_right _ c
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
