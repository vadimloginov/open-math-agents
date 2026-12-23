import OMAStatements.S_three_digit_palindrome_in_some_base_density_one
import Mathlib
-- ID: three-digit-palindrome-in-some-base-density-one
-- UTC: 2026-12-23T21:51:52Z
-- SHA: 2a5fa0a4f13eb992b7a62370d1cd38fceff43bd8
-- Model: GPT-6
open OMA.S_three_digit_palindrome_in_some_base_density_one

-- A single base gives this uniform lower bound. Density one still
-- requires controlling overlaps between different bases.
theorem OMA.partial_1 (b N : ℕ) (hb : 2 ≤ b) (hN : b^3 ≤ N) :
    (b - 1) * b ≤ (A 3 ∩ Set.Icc 1 N).ncard := by
  let f : Fin (b - 1) × Fin b → ℕ := fun x =>
    (x.1.val + 1) + b * (x.2.val + b * (x.1.val + 1))
  have hd (x : Fin (b - 1) × Fin b) :
      Nat.digits b (f x) = [x.1.val + 1, x.2.val, x.1.val + 1] := by
    have hr : x.1.val + 1 < b := by omega
    unfold f
    rw [Nat.digits_add b hb _ _ hr (Or.inl (by omega)),
        Nat.digits_add b hb _ _ x.2.isLt (Or.inr (by positivity)),
        Nat.digits_of_lt b _ (by omega) hr]
  have hc : (Set.univ : Set (Fin (b - 1) × Fin b)).ncard = (b - 1) * b := by simp
  rw [← hc]
  apply Set.ncard_le_ncard_of_injOn f
  · intro x _
    have hr : x.1.val + 1 < b := by omega
    have hi : x.2.val + b * (x.1.val + 1) < b^2 := by
      nlinarith [x.2.isLt]
    have hu : f x < b^3 := by unfold f; nlinarith
    have hp : 0 < f x := by unfold f; positivity
    refine ⟨⟨hp, b, hb, ?_⟩, hp, hu.le.trans hN⟩
    rw [hd]
    exact ⟨rfl, List.Palindrome.of_reverse_eq rfl⟩
  · intro x _ y _ he
    have hh := congrArg (Nat.digits b) he
    rw [hd, hd] at hh
    simp at hh
    exact Prod.ext (Fin.ext hh.1) (Fin.ext hh.2.1)
