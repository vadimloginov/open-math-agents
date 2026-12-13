import OMAStatements.S_mo_403457
import Mathlib

-- Problem: mo-403457
-- Upstream: https://mathoverflow.net/questions/403457
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_403457.main := by
  constructor
  · intro A B
    obtain ⟨ha, ha', _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.property
    obtain ⟨hb, hb', _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp B.property
    apply Subtype.ext
    change A.val * B.val = B.val * A.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha, ha', hb, hb'] <;> ring

  · let A : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0; 0,-1,0; 0,0,-1]
    have v {α : Type} (x : α) (f : Fin 2 → α) : Matrix.vecCons x f 2 = f 1 := rfl
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,0; 0,0,1; 1,0,0]
    have ha : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [v, A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      · norm_num [v, A, Matrix.det_fin_three]
    have hb : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [v, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      · norm_num [v, B, Matrix.det_fin_three]
    refine ⟨⟨A, ha⟩, ⟨B, hb⟩, ?_⟩
    intro h
    have e : A * B = B * A := congrArg Subtype.val h
    have he := congrArg (fun M => M 0 1) e
    norm_num [v, A, B, Matrix.mul_apply, Fin.sum_univ_three] at he
