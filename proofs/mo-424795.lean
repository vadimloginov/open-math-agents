import OMAStatements.S_mo_424795
import Mathlib

-- Problem: mo-424795
-- Upstream: https://mathoverflow.net/questions/424795
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_424795 in
theorem OMA.solution : type_of% @OMA.S_mo_424795.main := by
  intro a b c d
  set s := Real.sqrt ((a - d) ^ 2 + 4 * (b ^ 2 + c ^ 2)) with hsdef
  have hnn : 0 ≤ (a - d) ^ 2 + 4 * (b ^ 2 + c ^ 2) := by positivity
  have hs2 : s ^ 2 = (a - d) ^ 2 + 4 * (b ^ 2 + c ^ 2) := Real.sq_sqrt hnn
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨(a + d - s) / 2, (a + d + s) / 2, by linarith, ?_, ?_, ?_⟩
  · intro z
    have hs2c : (s : ℂ) ^ 2 = ((a : ℂ) - d) ^ 2 + 4 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) := by
      exact_mod_cast hs2
    rw [Matrix.det_fin_two]
    simp only [herm2, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination (1 / 4 : ℂ) * hs2c + (c : ℂ) ^ 2 * Complex.I_sq
  · nlinarith
  · constructor
    · intro h
      have hs : s = 0 := by linarith
      rw [hs] at hs2
      have h1 : (a - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b, sq_nonneg c]
      have h2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b, sq_nonneg c]
      have h3 : c ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b, sq_nonneg c]
      refine ⟨by nlinarith [pow_eq_zero_iff (n := 2) (a := a - d) (by norm_num) |>.1 h1],
        pow_eq_zero_iff (by norm_num) |>.1 h2, pow_eq_zero_iff (by norm_num) |>.1 h3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      have : s = 0 := by rw [hsdef]; simp
      rw [this]; ring
