import OMAStatements.S_mo_370616
import Mathlib

-- Problem: mo-370616
-- Upstream: https://mathoverflow.net/questions/370616
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_370616.main := by
  intro k L _ _ _
  constructor
  · intro f hf x y
    rw [hf, neg_zero]
  · intro ω alt coc x y z
    have skew (a b : L) : ω a b = -ω b a := by
      have h := alt (b + a)
      simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have h := coc x y z
    rw [skew ⁅y, z⁆ x, ← lie_skew z x, map_neg, LinearMap.neg_apply,
      skew ⁅x, z⁆ y, neg_neg] at h
    linear_combination -h
