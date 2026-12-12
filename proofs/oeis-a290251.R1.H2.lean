import OMAReductions.R_oeis_a290251_R1
import Mathlib

-- Step oeis-a290251.R1.H2: hypothesis H2 of reduction oeis-a290251.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a290251


namespace OMA.AuxStep

open OMA.S_oeis_a290251

lemma zeros (n x : ℕ) (hx : x < 2 ^ n) :
    (Nat.digits 2 (2 ^ (n + 1) + x)).count 0 =
      (Nat.digits 2 (2 ^ n + x)).count 0 + 1 := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by omega
    subst x
    decide
  | succ n ih =>
    have h : x / 2 < 2 ^ n := by rw [pow_succ] at hx; omega
    have split (m : ℕ) : Nat.digits 2 (2 ^ (m + 1) + x) =
        x % 2 :: Nat.digits 2 (2 ^ m + x / 2) := by
      rw [show 2 ^ (m + 1) + x = x % 2 + 2 * (2 ^ m + x / 2) by
        rw [pow_succ]; omega]
      exact Nat.digits_add 2 (by decide) _ _ (by omega) (.inr (by positivity))
    rw [split (n + 1), split n, List.count_cons, List.count_cons, ih _ h]
    omega

lemma nextRow (n k : ℕ) (hk : 1 ≤ k) (h : k ≤ rowLen n) :
    T (n + 1) k = T n k + 1 ∧ k ≤ rowLen (n + 1) := by
  cases n with
  | zero =>
    simp [rowLen] at h
    have : k = 1 := by omega
    subst k
    decide
  | succ n =>
    simp only [rowLen, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at h ⊢
    constructor
    · simp only [T, rowStart, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
        Nat.add_sub_assoc hk, a, if_neg (show 2 ^ (n + 1) + (k - 1) ≠ 0 by positivity),
        if_neg (show 2 ^ n + (k - 1) ≠ 0 by positivity)]
      rw [zeros n (k - 1) (by omega), Nat.add_assoc]
    · rw [pow_succ]
      omega

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a290251_R1.H2 := by
  intro k hk m
  open OMA.S_oeis_a290251 in
    suffices T (firstRow k + m) k = T (firstRow k) k + m ∧
        k ≤ rowLen (firstRow k + m) from this.1
    induction m with
    | zero =>
      refine ⟨rfl, Nat.sInf_mem (s := {n | k ≤ rowLen n}) ?_⟩
      exact ⟨k + 1, by simpa [rowLen] using k.lt_two_pow_self.le⟩
    | succ m ih =>
      obtain ⟨he, hl⟩ := OMA.AuxStep.nextRow _ _ hk ih.2
      exact ⟨he.trans (congrArg Nat.succ ih.1), hl⟩
