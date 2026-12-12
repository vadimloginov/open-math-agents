import OMAReductions.R_OeisA87207_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Step OeisA87207.conjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA87207.conjecture.R1.H2.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OeisA87207


theorem OMA.solution : OMA.R_OeisA87207_conjecture_R1_H2_R1_H1_R1.H1 := by
  constructor
  · exact ⟨5, by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
        OeisA87207.a, Nat.support_factorization]
      decide +kernel⟩
  · exact ⟨4, by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
        OeisA87207.a, Nat.support_factorization]
      decide +kernel⟩
