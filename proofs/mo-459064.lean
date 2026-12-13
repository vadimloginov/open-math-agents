import OMAStatements.S_mo_459064
import Mathlib

-- Problem: mo-459064
-- Upstream: https://mathoverflow.net/questions/459064
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459064.main) := by
  intro h
  have hs : (1 : ℂ) + 2 * Complex.I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  simp only [Complex.tan_arg, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg] at h
  specialize h 1 (2 * Complex.I) one_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    hs (by norm_num)
  norm_num at h
