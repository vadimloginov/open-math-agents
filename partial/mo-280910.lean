import OMAStatements.S_mo_280910
import Mathlib

-- ID: mo-280910
-- UTC: 2026-12-22T22:17:41Z
-- SHA: dba3c832abf4b78c63b0cb394d40a76de205d78c
-- Model: GPT-6
-- Missing geometric implication: a common genus-two cover would yield
-- some prime l with a common Frobenius root at all good primes p ≠ l.

open OMA.S_mo_280910

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem OMA.partial_1 (l : ℕ) [Fact l.Prime] :
    ∃ p : ℕ, p.Prime ∧ p ≠ l ∧ goodAt (-1) 0 p ∧ goodAt 1 1 p ∧
      ¬ commonRoot (-1) 0 1 1 p l := by
  by_cases h : l = 5
  · subst l
    refine ⟨7, by decide, by decide, by unfold goodAt; decide, by unfold goodAt; decide, ?_⟩
    rintro ⟨z, a, b⟩
    have t : traceAt (-1) 0 7 = 0 := by decide
    have s : traceAt 1 1 7 = 3 := by decide
    rw [t] at a
    rw [s] at b
    norm_num at a b
    have e : (63 : AlgebraicClosure (ZMod 5)) = 0 := by
      linear_combination (9 - 3*z)*a + 3*z*b
    have bad : 5 ∣ 63 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod 5)) 5 63).mp (by norm_num; exact e)
    contradiction
  · refine ⟨5, by decide, Ne.symm h, by unfold goodAt; decide, by unfold goodAt; decide, ?_⟩
    rintro ⟨z, a, b⟩
    have t : traceAt (-1) 0 5 = -2 := by decide
    have s : traceAt 1 1 5 = -3 := by decide
    rw [t] at a
    rw [s] at b
    norm_num at a b
    have e : (5 : AlgebraicClosure (ZMod l)) = 0 := by
      linear_combination (z + 3)*a - (z + 2)*b
    have bad : l ∣ 5 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod l)) l 5).mp (by norm_num; exact e)
    exact h ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide : Nat.Prime 5)).mp bad)

#print axioms OMA.partial_1
