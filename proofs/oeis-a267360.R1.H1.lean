import OMAReductions.R_oeis_a267360_R1
import Mathlib

-- Step oeis-a267360.R1.H1: hypothesis H1 of reduction oeis-a267360.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a267360


namespace OMA.AuxStep
open OMA.S_oeis_a267360

def bg : ℕ → Bool
  | 0 => false
  | n + 1 => !(bg n)

lemma outside (n : ℕ) (x : ℤ) (h : x < -(n : ℤ) ∨ n < x) :
    state 125 n x = bg n := by
  induction n generalizing x with
  | zero => simp [state, bg, show x ≠ 0 by omega]
  | succ n ih =>
    rw [state, step, ih _ (by omega), ih x (by omega), ih (x+1) (by omega), bg]
    cases bg n <;> rfl

lemma shift (n : ℕ) (hn : 5 ≤ n) (x : ℤ) :
    state 125 (n+2) x = state 125 n (x+2) := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    by_cases h : x < -7 ∨ 7 < x
    · rw [outside 7 x (by omega), outside 5 (x+2) (by omega)]
      rfl
    have hl : -7 ≤ x := by omega
    have hu : x ≤ 7 := by omega
    interval_cases x <;> decide
  | succ n hn ih =>
    change step 125 (state 125 (n+2)) x = step 125 (state 125 n) (x+2)
    unfold step
    rw [ih, ih x, ih (x+1), show x-1+2 = x+2-1 by omega, show x+1+2 = x+2+1 by omega]

def tailBits (b : Bool) : ℕ := ∑ i ∈ Finset.range 4, b.toNat * 2 ^ i

lemma row (n : ℕ) (hn : 5 ≤ n) :
    a (n+2) = tailBits (bg n) + a n * 16 := by
  unfold a rowValue tailBits
  rw [show 2*(n+2)+1 = 4+(2*n+1) by omega, Finset.sum_range_add, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [shift n hn, outside n _ (by omega)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [shift n hn, show ((↑(n+2 : ℕ) : ℤ) - ↑(4+i : ℕ) + 2) = (n : ℤ) - i by omega,
      pow_add]
    ring

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_oeis_a267360_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 + 2 := ⟨n-4, by omega⟩
  rw [Nat.add_sub_cancel, show m+2+2-4 = m by omega, row (m+2) (by omega),
    row m (by omega), bg, bg, Bool.not_not]
  push_cast
  ring
