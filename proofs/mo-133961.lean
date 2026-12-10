import OMAStatements.S_mo_133961
import Mathlib

-- Problem: mo-133961
-- Upstream: https://mathoverflow.net/questions/133961
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_133961.main := by
  intro V _ _ B hsym hpos x y
  have h : ∀ t : ℝ, 0 ≤ B y y * (t * t) + (2 * B x y) * t + B x x := by
    intro t
    have := hpos (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [hsym y x] at this
    nlinarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith
