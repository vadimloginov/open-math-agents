import OMAStatements.S_oeis_a190846
import Mathlib

-- Problem: oeis-a190846
-- Upstream: https://oeis.org/A190846
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.AuxA190846

theorem key (m c k : ℕ) (hc : 0 < c) :
    (if c < 2 * (m % c) ∨ (c = 2 * (m % c) ∧ Odd (m / c)) then m / c + 1 else m / c) = k ↔
      2 * Nat.dist m (c * k) < c ∨ (2 * Nat.dist m (c * k) = c ∧ Even k) := by
  have hdm := Nat.div_add_mod m c
  have hr := Nat.mod_lt m hc
  generalize m / c = q at *
  generalize m % c = r at *
  subst hdm
  unfold Nat.dist
  rcases lt_trichotomy k q with hk | rfl | hk
  · have h1 : c * (k + 1) ≤ c * q := Nat.mul_le_mul_left c hk
    rw [Nat.mul_succ] at h1
    constructor
    · intro h
      split_ifs at h <;> omega
    · intro h
      exfalso
      rcases h with h | ⟨h, _⟩ <;> omega
  · have hd : c * k + r - c * k + (c * k - (c * k + r)) = r := by omega
    rw [hd]
    rcases Nat.even_or_odd k with he | ho
    · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
      simp only [hno, he, and_false, and_true, or_false]
      split_ifs <;> omega
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
      simp only [ho, hne, and_false, and_true, or_false]
      split_ifs <;> omega
  · rcases Nat.lt_or_ge (q + 1) k with hk2 | hk2
    · have h1 : c * (q + 1 + 1) ≤ c * k := Nat.mul_le_mul_left c hk2
      rw [Nat.mul_succ, Nat.mul_succ] at h1
      constructor
      · intro h
        split_ifs at h <;> omega
      · intro h
        exfalso
        rcases h with h | ⟨h, _⟩ <;> omega
    · have hkq : k = q + 1 := by omega
      subst hkq
      have hd : c * q + r - c * (q + 1) + (c * (q + 1) - (c * q + r)) = c - r := by
        rw [Nat.mul_succ]; omega
      rw [hd, Nat.even_add_one]
      rcases Nat.even_or_odd q with he | ho
      · have hno : ¬ Odd q := Nat.not_odd_iff_even.mpr he
        simp only [hno, he, and_false, or_false, not_true_eq_false]
        split_ifs <;> omega
      · have hne : ¬ Even q := Nat.not_even_iff_odd.mpr ho
        simp only [ho, hne, and_true, not_false_eq_true]
        split_ifs <;> omega

end OMA.AuxA190846

theorem OMA.solution : type_of% @OMA.S_oeis_a190846.main := by
  intro n k _
  exact OMA.AuxA190846.key _ (n + 1) k (by omega)

