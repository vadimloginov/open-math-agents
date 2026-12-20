import OMAStatements.S_mo_478904
import Mathlib

-- Problem: mo-478904
-- Upstream: https://mathoverflow.net/questions/478904
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_478904 ModularForm UpperHalfPlane ModularGroup SlashInvariantForm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478904.main) := by
  let g : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![1, -1; 2, -1], by norm_num [Matrix.det_fin_two]⟩
  have fixg : g • tau = tau := by
    apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply]
    norm_num [g, tau]
    apply (div_eq_iff (by norm_num [Complex.ext_iff])).2
    norm_num [Complex.ext_iff]
  have hd : denom g tau = Complex.I := by
    change (((2 : ℤ) : ℝ) : ℂ) * (tau : ℂ) + (((-1 : ℤ) : ℝ) : ℂ) = Complex.I
    norm_num [tau]
    ring
  have h := slash_action_eqn'' E₆ (show Matrix.SpecialLinearGroup.mapGL ℝ g ∈ (Matrix.SpecialLinearGroup.mapGL ℝ (R := ℤ)).range from ⟨g, rfl⟩) tau
  change E₆ (g • tau) = denom g tau ^ (6 : ℤ) * E₆ tau at h
  rw [fixg, hd] at h
  have hi : Complex.I ^ (6 : ℤ) = -1 := by
    norm_num
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [hi] at h
  have hz : E₆ tau = 0 := by linear_combination h / 2
  have hj : j₁A tau = 1728 := by
    rw [j₁A, div_pow, ← pow_mul]
    change E₄ tau ^ 3 / discriminant tau = 1728
    apply (div_eq_iff (discriminant_ne_zero tau)).2
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, hz]
    ring
  have ha : alpha₁ tau = 1 / 2 := by
    norm_num [alpha₁, hj, Complex.zero_cpow]
  intro he
  rw [ha, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at he
  by_cases hf : F (1 / 2) = 0
  · rw [hf] at he
    norm_num [tau, Complex.ext_iff, pow_two] at he
  · rw [div_self hf] at he
    norm_num [tau, Complex.ext_iff, pow_two] at he
