import OMAStatements.S_mo_116544
import Mathlib

-- Problem: mo-116544
-- Upstream: https://mathoverflow.net/questions/116544
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_116544.main := by
  intro φ hzero hone unique combine
  have powers (x : ℕ) : φ x (2 ^ x) := by
    induction x with
    | zero => simpa using hzero
    | succ x ih =>
      rw [pow_succ]
      exact combine x 1 _ _ ih hone
  constructor
  · intro x y
    exact ⟨fun h => unique x y _ h (powers x), fun h => h.symm ▸ powers x⟩
  · intro x₁ x₂ y₁ y₂ hle h₁ h₂
    rw [unique x₁ y₁ _ h₁ (powers x₁), unique x₂ y₂ _ h₂ (powers x₂)]
    exact Nat.pow_le_pow_right (by decide) hle
