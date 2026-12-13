import OMAStatements.S_mo_70319
import Mathlib

-- Problem: mo-70319
-- Upstream: https://mathoverflow.net/questions/70319
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_70319.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ a b c
    exact ⟨-c + a, -c + b, by simp, by simp⟩
  · intro n _ c a b e d f g h k ha hb
    have period (x : (ZMod n)ˣ) : x ^ Nat.totient n = 1 := by
      rw [← ZMod.card_units_eq_totient, pow_card_eq_one]
    constructor
    · rw [← ha, ← pow_mul, pow_eq_pow_of_modEq h (period a), pow_one]
    · rw [← hb, ← pow_mul, pow_eq_pow_of_modEq k (period b), pow_one]
  · refine ⟨⟨2, 39, by decide, by decide⟩, ⟨30, 18, by decide, by decide⟩,
      ⟨51, 74, by decide, by decide⟩, 7, 43, 13, 37, ?_⟩
    decide
