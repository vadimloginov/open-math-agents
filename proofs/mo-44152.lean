import OMAStatements.S_mo_44152
import Mathlib

-- Problem: mo-44152
-- Upstream: https://mathoverflow.net/questions/44152
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_44152

theorem OMA.solution : type_of% @OMA.S_mo_44152.main := by
  intro K _ _ q r hq
  refine ⟨by simp [derivCoeff], ?_, ?_⟩
  · rintro (_ | n) hn
    · omega
    simp only [derivCoeff, Nat.factorial_succ, Nat.cast_mul, pow_succ, mul_inv_rev]
    ring
  · intro N
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    rintro (_ | n) hi
    · simp at hi
    have hf : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [show 1 - r * q⁻¹ = (-1) * (r - q) * q⁻¹ by field_simp; ring,
      mul_pow, mul_pow, inv_pow, derivCoeff, Nat.factorial_succ, Nat.cast_mul,
      pow_succ (-1 : K)]
    field_simp
