import OMAStatements.S_mo_52318
import Mathlib

-- Problem: mo-52318
-- Upstream: https://mathoverflow.net/questions/52318
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_52318.main := by
  intro p hp
  constructor
  · rintro ⟨q, hq, hlt, -⟩ rfl
    exact (Nat.not_lt_of_ge hq.two_le) hlt
  intro hodd
  let : Fact p.Prime := ⟨hp⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hc
  by_contra h
  push Not at h
  have all_sq : ∀ n : ℕ, n < p → IsSquare (n : ZMod p) := by
    refine induction_on_primes ?_ ?_ ?_
    · exact fun _ => ⟨0, by simp⟩
    · exact fun _ => ⟨1, by simp⟩
    intro q a hq ih hlt
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    rw [Nat.cast_mul]
    exact (h q hq (lt_of_le_of_lt (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero ha)) hlt)).mul
      (ih (lt_of_le_of_lt (Nat.le_mul_of_pos_left a hq.pos) hlt))
  exact hx (by simpa using all_sq x.val x.val_lt)
