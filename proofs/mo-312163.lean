import OMAStatements.S_mo_312163
import Mathlib

-- Problem: mo-312163
-- Upstream: https://mathoverflow.net/questions/312163
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_312163
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_312163.main := by
  constructor
  · intro n A _ _ π
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intros
      simp [tracePairing, add_mul]
    · intros
      simp [tracePairing]
    · intros
      simp [tracePairing, mul_add]
    · intros
      simp [tracePairing]
    · intros
      simp [tracePairing, ← Matrix.trace_conjTranspose]
    · intro f
      obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp
        (Matrix.posSemidef_self_mul_conjTranspose (π f)).trace_nonneg
      exact ⟨hr, hi.symm⟩
  · intro n M
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff
