import OMAStatements.S_mo_332041
import Mathlib

-- Problem: mo-332041
-- Upstream: https://mathoverflow.net/questions/332041
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped RealInnerProductSpace


theorem OMA.solution : type_of% @OMA.S_mo_332041.main := by
  intro H _ _ p hp u v
  by_cases h : u = v
  · subst v
    simp
  have he : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hs : 0 < ‖u‖ ^ (p - 2) + ‖v‖ ^ (p - 2) := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => h (hu.trans hv.symm)
      exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) _)
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hm : 0 ≤ (‖u‖ ^ (p - 2) - ‖v‖ ^ (p - 2)) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    rcases le_total ‖u‖ ‖v‖ with huv | hvu
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg _) huv he))
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) huv 2))
    exact mul_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg _) hvu he))
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hvu 2))
  have hd := mul_pos hs (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2)
  have hi :
      2 * ⟪‖u‖ ^ (p - 2) • u - ‖v‖ ^ (p - 2) • v, u - v⟫ =
        (‖u‖ ^ (p - 2) + ‖v‖ ^ (p - 2)) * ‖u - v‖ ^ 2 +
        (‖u‖ ^ (p - 2) - ‖v‖ ^ (p - 2)) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq (u - v)]
    simp only [inner_sub_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring
  have ht : 0 < ⟪‖u‖ ^ (p - 2) • u - ‖v‖ ^ (p - 2) • v, u - v⟫ := by
    linarith only [hi, add_pos_of_pos_of_nonneg hd hm]
  exact ⟨ht.le, iff_of_false ht.ne' h⟩
