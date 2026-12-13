import OMAStatements.S_mo_303323
import Mathlib

-- Problem: mo-303323
-- Upstream: https://mathoverflow.net/questions/303323
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_303323

theorem OMA.solution : type_of% @OMA.S_mo_303323.main := by
  constructor
  · intro R _ A
    unfold minor2
    ring
  · intro n A h i j hij
    have hi : i.val < n := by omega
    by_cases hj : j.val < n
    · simp only [minor2, twistedShift, dif_pos hi, dif_pos hj]
      exact h ⟨i.val + 1, Nat.succ_lt_succ hi⟩ ⟨j.val + 1, Nat.succ_lt_succ hj⟩
        (Nat.succ_lt_succ hij)
    · simp only [minor2, twistedShift, dif_pos hi, dif_neg hj]
      apply le_trans (h 0 ⟨i.val + 1, Nat.succ_lt_succ hi⟩ (Nat.zero_lt_succ _))
      unfold minor2
      exact le_of_eq (by ring)
