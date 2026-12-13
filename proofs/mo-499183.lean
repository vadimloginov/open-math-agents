import OMAStatements.S_mo_499183
import Mathlib

-- Problem: mo-499183
-- Upstream: https://mathoverflow.net/questions/499183
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_499183.main := by
  intro R _ r s
  let f : Matrix.GeneralLinearGroup (Fin r) R × Matrix.GeneralLinearGroup (Fin s) R →*
      Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
    { toFun := fun p => Matrix.fromBlocks p.1.val 0 0 p.2.val
      map_one' := Matrix.fromBlocks_one
      map_mul' := by
        intro p q
        rw [Matrix.fromBlocks_multiply]
        simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
        rfl }
  refine ⟨f.toHomUnits, ?_, fun _ _ => rfl, fun A B => Matrix.det_fromBlocks_zero₂₁ A.val 0 B.val⟩
  intro p q h
  have e : Matrix.fromBlocks p.1.val 0 0 p.2.val =
      Matrix.fromBlocks q.1.val 0 0 q.2.val := congrArg Units.val h
  obtain ⟨h₁, _, _, h₂⟩ := Matrix.fromBlocks_inj.mp e
  exact Prod.ext (Units.ext h₁) (Units.ext h₂)
