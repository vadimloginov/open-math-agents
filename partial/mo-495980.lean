import OMAStatements.S_mo_495980
import Mathlib
-- ID: mo-495980
-- UTC: 2026-12-25T13:23:44Z
-- SHA: 49d6cf212ca486114e79b4a0a2af43726d34ed59
-- Model: GPT-6
-- The analytic identification and the finite nonvanishing certificate remain.
open OMA.S_mo_495980
set_option maxHeartbeats 800000 in
theorem OMA.partial_1 (P : ℚ → ℂ) (hi : invariant P) (hf : finitePeriods P) :
    ∀ k : ℤ, P ((7:ℚ)^k*cusp) ≠ P 0 := by
  have pos (n : ℕ) : P ((7:ℚ)^n*cusp) ≠ P 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 16
      · exact hf.1 n h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      have e := hi.1 ((7:ℚ)^j*cusp) (13742794229664*7^j)
      push_cast at e
      rw [show (7:ℚ)^(16+j)*cusp = _ from
        (show (7:ℚ)^(16+j)*cusp = 7^j*cusp+13742794229664*7^j by
          rw [pow_add]; unfold cusp; ring), e]
      exact ih j (by omega)
  have neg (n : ℕ) : P (cusp/(7:ℚ)^n) ≠ P 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 10
      · exact hf.2 n h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      have e := hi.2 (cusp/7^(j+1)) (3614200*7^j) (by unfold cusp; positivity)
      push_cast at e
      rw [show (10+j) = j+1+9 by omega, pow_add]
      convert (e.symm ▸ ih (j+1) (by omega) : P (cusp/7^(j+1)/(1+189*(3614200*7^j)*(cusp/7^(j+1)))) ≠ P 0) using 2
      unfold cusp
      rw [pow_succ]
      field_simp
      ring
  rintro (n|n)
  · simpa using pos n
  · simpa [zpow_negSucc, div_eq_mul_inv, mul_comm] using neg (n+1)
#print axioms OMA.partial_1
