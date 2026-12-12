import OMAStatements.S_mo_247377
import Mathlib

-- Problem: mo-247377
-- Upstream: https://mathoverflow.net/questions/247377
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_247377

theorem OMA.solution : type_of% @OMA.S_mo_247377.main := by
  have fin (n x : ℕ) : fFin n x = x + n := by
    unfold fFin
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  have om (x : ℕ) : fOmega x = 2 * x := by
    rw [fOmega, fin, two_mul]
  have add (n x : ℕ) : fOmegaAdd n x = 2 ^ n * x := by
    unfold fOmegaAdd
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', om, ih, pow_succ', mul_assoc]
  have two (x : ℕ) : fOmegaTwo x = 2 ^ x * x := add x x
  refine ⟨fin, om, add, two, ?_, ?_, ?_, ?_⟩
  · intro n a b h
    rw [fin, fin]
    exact Nat.add_lt_add_right h n
  · intro a b h
    rw [om, om]
    exact Nat.mul_lt_mul_of_pos_left h (by decide)
  · intro n a b h
    rw [add, add]
    exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  · intro a b h
    rw [two, two]
    calc
      2 ^ a * a < 2 ^ a * b := Nat.mul_lt_mul_of_pos_left h (by positivity)
      _ ≤ 2 ^ b * b := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) h.le)
