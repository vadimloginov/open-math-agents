import OMAStatements.S_mo_160810
import Mathlib

-- Problem: mo-160810
-- Upstream: https://mathoverflow.net/questions/160810
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_160810

theorem OMA.solution : type_of% @OMA.S_mo_160810.main := by
  constructor
  · intro R A _ _ _ q T h
    dsimp only
    constructor
    · rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one, h, smul_add,
        smul_smul, smul_smul, mul_sub, Units.inv_mul, mul_one, one_smul,
        add_comm, add_sub_cancel_right]
    · rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h, smul_add,
        smul_smul, smul_smul, mul_sub, Units.inv_mul, mul_one, one_smul,
        add_comm, add_sub_cancel_right]
  · intro R _ q a z hz
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w
      apply Prod.ext <;> simp only [heckeMul] <;> ring
    · intro u v
      apply Prod.ext <;> simp only [heckeMul] <;> ring
    · intro u
      simp [heckeMul]
    · simp [heckeMul]
    · simp [heckeMul]
      ring
    · simp only [markov2, heckeMul]
      ring
    · simp only [markov2]
      linear_combination (↑q⁻¹ : R) * z * hz
