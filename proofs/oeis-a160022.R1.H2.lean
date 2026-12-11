import OMAReductions.R_oeis_a160022_R1
import Mathlib

-- Step oeis-a160022.R1.H2: hypothesis H2 of reduction oeis-a160022.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Polynomial


theorem OMA.solution : OMA.R_oeis_a160022_R1.H2 := by
  unfold OMA.R_oeis_a160022_R1.H2
  have hm : (Polynomial.X ^ 4 + Polynomial.C (706 : ℤ) : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_add_C 706 (by norm_num)
  have hdeg : (Polynomial.X ^ 4 + Polynomial.C (706 : ℤ) : Polynomial ℤ).natDegree = 4 := by
    rw [Polynomial.natDegree_X_pow_add_C]
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)
  have hE : (Polynomial.X ^ 4 + Polynomial.C (706 : ℤ) : Polynomial ℤ).IsEisensteinAt
      (Ideal.span {(2 : ℤ)}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro n hn
      rw [hdeg] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [Polynomial.coeff_X_pow]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [Polynomial.coeff_X_pow]
  exact hE.irreducible hP hm.isPrimitive (by rw [hdeg]; norm_num)
