import OMAReductions.R_oeis_a001277_R1
import Mathlib

-- Step oeis-a001277.R1.H1: hypothesis H1 of reduction oeis-a001277.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a001277


namespace OMA.AuxStep
open OMA.S_oeis_a001277 Finset

lemma aux (b r : ℕ) (h : b ≤ r) :
    avoid (r+1) (b+1) = (r:ℤ)*avoid r b + (b:ℤ)*avoid (r-1) (b-1) := by
  induction b generalizing r with
  | zero =>
    simp [avoid, Nat.factorial_succ]
    ring
  | succ b ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [avoid, Nat.succ_sub_one, ih (r+1) (by omega)]
      nth_rw 1 [ih r (by omega)]
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      rw [avoid.eq_2 (r+1) b, Nat.succ_sub_one]
      cases b with
      | zero => simp only [Nat.cast_zero]; ring
      | succ b =>
        rw [avoid.eq_2 r b]
        simp only [Nat.succ_sub_one]
        ring

lemma diff (n : ℕ) : avoid (n+1) (n+1) - (n+1:ℤ)*avoid n n =
    if Even n then -1 else 1 := by
  induction n with
  | zero => simp [avoid]
  | succ n ih =>
    rw [aux (n+1) (n+1) le_rfl]
    simp only [Nat.even_add_one]
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    by_cases hn : Even n <;> simp [hn] at ih ⊢ <;> linarith

lemma asum (n : ℕ) : a n = ∑ r ∈ Ico 1 n, (r:ℤ)*avoid r (r-1) := by
  unfold a
  simp only [sum_const, card_range, nsmul_eq_mul]
  simpa using sum_Ico_reflect (fun r => (r:ℤ)*avoid r (r-1)) 1
    (m := n) (n := n) (by omega)

lemma step (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) - fixedBlock (n+1) = a n - fixedBlock n +
      (if Even n then -1 else 1) := by
  rw [asum, asum, sum_Ico_succ_top hn]
  unfold fixedBlock
  rw [sum_range_succ]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
  cases n with
  | zero => omega
  | succ n =>
    have hd := diff n
    simp only [Nat.even_add_one]
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    rw [avoid.eq_2 (n+1) n, Nat.succ_sub_one] at hd ⊢
    by_cases he : Even n <;> simp [he] at hd ⊢ <;> linarith

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a001277_R1.H1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hs := OMA.AuxStep.step n (by omega)
    simp only [Nat.even_add_one]
    by_cases he : Even n <;> simp [he] at hs ih ⊢ <;> omega
