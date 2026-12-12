import OMAStatements.S_mo_366566
import Mathlib

-- Problem: mo-366566
-- Upstream: https://mathoverflow.net/questions/366566
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_366566.main := by
  intro M zero succ lt hzero hsucc N P base step
  have atNumeral (n : Nat) : P (OMA.S_mo_366566.numeral zero succ n) := by
    induction n with
    | zero => exact base
    | succ n ih => exact step _ ih
  induction N with
  | zero =>
    intro x hx
    exact (hzero x hx).elim
  | succ n ih =>
    intro x hx
    rcases (hsucc x (OMA.S_mo_366566.numeral zero succ n)).mp hx with h | rfl
    · exact ih x h
    · exact atNumeral n
