import OMAStatements.S_mo_79100
import Mathlib

-- Problem: mo-79100
-- Upstream: https://mathoverflow.net/questions/79100
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_79100.main := by
  intro h
  let a := ((1 / 2 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) +
    ((Complex.I / 2) ⊗ₜ[ℝ] Complex.I)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with ha | ha
  · have hu := ha.map (AlgHom.liftEquiv ℝ ℂ ℂ ℂ (AlgHom.id ℝ ℂ))
    simp only [a, map_add, AlgHom.liftEquiv_tmul, AlgHom.id_apply, smul_eq_mul] at hu
    rw [div_mul_eq_mul_div, mul_one, div_mul_eq_mul_div, Complex.I_mul_I] at hu
    norm_num at hu
  · have hu := ha.map (AlgHom.liftEquiv ℝ ℂ ℂ ℂ Complex.conjAe.toAlgHom)
    simp only [a, map_sub, map_one, map_add, AlgHom.liftEquiv_tmul, smul_eq_mul] at hu
    simp [div_mul_eq_mul_div, Complex.I_mul_I] at hu
    norm_num at hu
