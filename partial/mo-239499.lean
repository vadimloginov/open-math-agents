import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
-- ID: mo-239499
-- UTC: 2026-12-26T09:24:33Z
-- SHA: 66cb8143291ca14c4c7aa3485e7df61292ffb015
-- Model: GPT-6
-- The converse remains open here: exclude composite N satisfying the divisibility.

theorem OMA.partial_1 (n : ℕ) (hn : n % 2 = 1) :
    let N := 2 ^ 2 + n ^ 2
    Nat.Prime N → N ∣ 2 ^ ((N - 1) / 2) + 1 := by
  intro N hp
  have hm : N % 8 = 5 := by
    change (4 + n ^ 2) % 8 = 5
    rw [Nat.add_mod, Nat.pow_mod]
    have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rcases h with h | h | h | h <;> rw [h]
  let _ : Fact N.Prime := ⟨hp⟩
  have he := legendreSym.eq_pow N 2
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, hm,
      show ZMod.χ₈ (5 : ℕ) = -1 by decide, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at he
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, show (N - 1) / 2 = N / 2 by omega, ← he, neg_add_cancel]
