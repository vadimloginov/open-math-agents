import OMAStatements.S_mo_387402
import Mathlib

-- Problem: mo-387402
-- Upstream: https://mathoverflow.net/questions/387402
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_387402.main := by
  intro E _ _ n df dg η
  constructor
  · rintro (rfl | rfl) <;> simp
  intro hn ho hp
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) :=
    div_pos (by linarith) (mul_pos (by norm_num) (by linarith))
  have he := (mul_eq_zero.mp hp).resolve_left hc.ne'
  rw [inner_sub_right, inner_add_right, ho, add_zero, real_inner_self_eq_norm_sq,
    sub_eq_zero] at he
  have hd := norm_sub_sq_real df dg
  rw [← he] at hd
  have hb : ‖df‖ ≤ ‖dg‖ := by
    nlinarith [sq_nonneg ‖df - dg‖, norm_nonneg dg]
  refine ⟨he, ?_, hb, ?_, ?_⟩
  · have hs := norm_sub_sq_real df ((1 / 2 : ℝ) • dg)
    rw [real_inner_smul_right, ← he, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hs
    nlinarith [norm_nonneg (df - (1 / 2 : ℝ) • dg), norm_nonneg dg]
  · constructor
    · intro h
      rw [h] at hd
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      nlinarith
    · rintro rfl
      rfl
  · intro h
    rw [h, norm_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
