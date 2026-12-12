import OMAStatements.S_mo_313094
import Mathlib

-- Problem: mo-313094
-- Upstream: https://mathoverflow.net/questions/313094
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_313094.main := by
  have sum_eq (a b c : ℕ) :
      OMA.S_mo_313094.eulerChar a b c + OMA.S_mo_313094.signature b c =
        2 * (1 - (a : ℤ) + b) := by
    unfold OMA.S_mo_313094.eulerChar OMA.S_mo_313094.signature
    ring
  have dim_eq (n : ℕ) (q : ℤ) (a b c : ℕ) :
      OMA.S_mo_313094.ahsVirtualDim n q a b c =
        4 * (n : ℤ) * q - ((n : ℤ) ^ 2 - 1) * (1 - (a : ℤ) + b) := by
    unfold OMA.S_mo_313094.ahsVirtualDim
    rw [sum_eq, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  have coeff (n : ℕ) (hn : 2 ≤ n) : 1 ≤ (n : ℤ) ^ 2 - 1 := by
    have h : (2 : ℤ) ≤ n := by omega
    nlinarith
  refine ⟨?_, dim_eq, ?_, ?_, ?_⟩
  · intro a b c
    exact ⟨sum_eq a b c, ⟨_, sum_eq a b c⟩⟩
  · intro n hn
    refine ⟨(n : ℤ) ^ 2 - 1, 4 * n - 1, coeff n hn, ?_⟩
    rw [dim_eq, Nat.cast_sub (by omega : 1 ≤ 4 * n)]
    push_cast
    ring
  · intro n q a b c
    rw [dim_eq, sub_neg]
  · intro n q m hn
    let k := (4 * (n : ℤ) * q - m).toNat
    refine ⟨k, ?_⟩
    rw [dim_eq, Nat.cast_zero, sub_zero]
    have h := mul_le_mul_of_nonneg_right (coeff n hn) (by positivity : 0 ≤ 1 + (k : ℤ))
    rw [one_mul] at h
    dsimp [k] at *
    omega
