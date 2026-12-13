import OMAStatements.S_mo_371570
import Mathlib

-- Problem: mo-371570
-- Upstream: https://mathoverflow.net/questions/371570
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_371570

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371570.main) := by
  intro h
  specialize h 1 1 [1] [2] (by decide) (by decide) (by simp) (by decide) (by decide)
  norm_num [connectedGW, disconnectedGW, profileFactor, hookCharacterProduct,
    hookCoefficient, vacuumCoefficient, Nat.factorial, bernoulli, bernoulli'_four] at h
