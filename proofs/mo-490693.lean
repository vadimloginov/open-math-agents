import OMAStatements.S_mo_490693
import Mathlib

-- Problem: mo-490693
-- Upstream: https://mathoverflow.net/questions/490693
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_490693.main := by
  intro n X lower hX
  constructor
  · intro inv
    have hex : ∃ a b, X a b ≠ 0 := by
      by_contra! h
      exact hX (Matrix.ext fun i j => h i j)
    obtain ⟨a, b, hab⟩ := hex
    have hba : b < a := lt_of_not_ge fun h => hab (lower a b h)
    refine ⟨a, b, hba, hab, ?_⟩
    let d : Fin n → ℂ := fun k => if k = a then 2 else if k = b then 2⁻¹ else 1
    obtain ⟨c, hc⟩ := inv d (by intro k; unfold d; split_ifs <;> norm_num)
    have weight (i j : Fin n) (h : X i j ≠ 0) : d i * (d j)⁻¹ = c := by
      apply mul_right_cancel₀ h
      have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hc
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at e
      rw [mul_right_comm]
      exact e
    have hc4 := weight a b hab
    norm_num [d, hba.ne] at hc4
    intro i j hij
    by_contra h
    have e := weight i j h
    rw [← hc4] at e
    unfold d at e
    split_ifs at e <;> (try norm_num at e)
    all_goals grind
  · rintro ⟨a, b, _, _, hs⟩ d _
    refine ⟨d a * (d b)⁻¹, ?_⟩
    ext i j : 2
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i ≠ a ∨ j ≠ b
    · simp [hs i j h]
    · push Not at h
      rw [h.1, h.2, mul_right_comm]
