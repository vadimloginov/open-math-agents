import OMAStatements.S_mo_458650
import Mathlib

-- Problem: mo-458650
-- Upstream: https://mathoverflow.net/questions/458650
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_458650

theorem OMA.solution : type_of% @OMA.S_mo_458650.main := by
  intro R _ k
  let f : Matrix (Fin k) (Fin k) R →ₗ[R] Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    { toFun := padMatrix
      map_add' := by
        intro A B
        ext i j
        simp only [Matrix.add_apply, padMatrix]
        split_ifs <;> simp
      map_smul' := by
        intro r A
        ext i j
        simp only [RingHom.id_apply, Matrix.smul_apply, padMatrix]
        split_ifs <;> simp }
  have mul (A B : Matrix (Fin k) (Fin k) R) : f (A * B) = f A * f B := by
    change padMatrix (A * B) = padMatrix A * padMatrix B
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp [padMatrix, hi, hj, Matrix.mul_apply]
  refine ⟨f, fun _ => rfl, ?_, ?_⟩
  · intro A B
    rw [map_sub, mul, mul]
  · intro A B h
    ext i j
    change padMatrix A = padMatrix B at h
    simpa [padMatrix] using congrArg (fun M => M i.castSucc j.castSucc) h
