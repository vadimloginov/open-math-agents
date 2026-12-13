import OMAStatements.S_mo_143481
import Mathlib

-- Problem: mo-143481
-- Upstream: https://mathoverflow.net/questions/143481
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_143481.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro S hS
    exact hS.1
  · intro x hx S hS
    exact hS.2 x (hx S hS)
  · intro S hS x hx
    exact hx S hS
  · intro r
    constructor
    · intro hr
      apply hr {x : ℝ | ∃ n : ℕ, (n : ℝ) = x}
      constructor
      · exact ⟨0, Nat.cast_zero⟩
      · rintro x ⟨n, rfl⟩
        exact ⟨n + 1, Nat.cast_succ n⟩
    · rintro ⟨n, rfl⟩ S hS
      induction n with
      | zero => simpa only [Nat.cast_zero] using hS.1
      | succ n ih =>
        rw [Nat.cast_succ]
        exact hS.2 _ ih
