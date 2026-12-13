import OMAStatements.S_mo_108903
import Mathlib

-- Problem: mo-108903
-- Upstream: https://mathoverflow.net/questions/108903
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_108903.main := by
  rintro L _ ⟨φ⟩ d hd ⟨α, h⟩
  have he := congrArg φ h
  rw [map_pow, map_neg, map_ratCast] at he
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  exact (neg_lt_zero.mpr hp).not_ge (he ▸ sq_nonneg (φ α))
