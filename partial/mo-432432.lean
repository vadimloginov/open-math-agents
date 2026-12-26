import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.Ring
-- ID: mo-432432
-- UTC: 2026-12-26T09:22:15Z
-- SHA: 66cb8143291ca14c4c7aa3485e7df61292ffb015
-- Model: GPT-6
-- It remains to classify z for which both factors are powerful away from 3.

theorem OMA.partial_1 (z : ℤ) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ z ^ 3 + 1 → (p : ℤ) ^ 2 ∣ z ^ 3 + 1) ↔
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 3 →
      ((p : ℤ) ∣ z + 1 → (p : ℤ) ^ 2 ∣ z + 1) ∧
      ((p : ℤ) ∣ z ^ 2 - z + 1 → (p : ℤ) ^ 2 ∣ z ^ 2 - z + 1) := by
  let a := z + 1
  let b := z ^ 2 - z + 1
  rw [show z ^ 3 + 1 = a * b by unfold a b; ring]
  have e : b = (z - 2) * a + 3 := by unfold a b; ring
  constructor
  · intro h p hp hn
    have H := Nat.prime_iff_prime_int.mp hp
    have sep (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) : False := by
      rw [e] at hb
      exact hn ((dvd_add_right (dvd_mul_of_dvd_right ha (z - 2))).mp hb)
    constructor
    · intro ha
      exact H.pow_dvd_of_dvd_mul_right 2 (sep ha) (h p hp (dvd_mul_of_dvd_left ha b))
    · intro hb
      exact H.pow_dvd_of_dvd_mul_left 2 (fun ha => sep ha hb) (h p hp (dvd_mul_of_dvd_right hb a))
  · intro h p hp hd
    have H := Nat.prime_iff_prime_int.mp hp
    by_cases ht : (p : ℤ) ∣ 3
    · have ha : (p : ℤ) ∣ a := by
        rcases H.dvd_or_dvd hd with ha | hb
        · exact ha
        · apply H.dvd_of_dvd_pow (n := 2)
          rw [show a ^ 2 = b + 3 * z by unfold a b; ring]
          exact dvd_add hb (dvd_mul_of_dvd_left ht z)
      rw [sq]
      exact mul_dvd_mul ha (e.symm ▸ dvd_add (dvd_mul_of_dvd_right ha (z - 2)) ht : (p : ℤ) ∣ b)
    · rcases H.dvd_or_dvd hd with ha | hb
      · exact dvd_mul_of_dvd_left ((h p hp ht).1 ha) b
      · exact dvd_mul_of_dvd_right ((h p hp ht).2 hb) a
