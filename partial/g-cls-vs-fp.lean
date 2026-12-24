import OMAStatements.S_g_cls_vs_fp
import Mathlib

-- ID: g-cls-vs-fp
-- UTC: 2026-12-24T11:12:05Z
-- SHA: c43e560e5ff0452ce41c27fedbb22c7385ee66ce
-- Upstream: 9a1bda6c952de8cb666a7fe9e1e7f8506be4c722
-- Model: GPT-6

open OMA.S_g_cls_vs_fp

-- This gives an exponential search bound, leaving polynomial TM2 time open.
theorem OMA.partial_1 (N V : BoolCircuit) (x : List Bool)
    (hx : x.length = N.outputs.length) :
    ∃ i < 2 ^ V.outputs.length,
      ((evalCircuit N)^[i] x).length = N.outputs.length ∧
      IsLocalOptSolution N V ((evalCircuit N)^[i] x) := by
  have bound (l : List Bool) : bitsToNat l < 2 ^ l.length := by
    induction l with
    | nil => simp [bitsToNat]
    | cons b l ih =>
      rw [bitsToNat, List.length_cons, pow_succ]
      split <;> omega
  let y := fun i : ℕ => (evalCircuit N)^[i] x
  have len (i : ℕ) : (y i).length = N.outputs.length := by
    cases i with
    | zero => exact hx
    | succ i => simp [y, Function.iterate_succ_apply', evalCircuit]
  by_contra h
  have growth (i : ℕ) (hi : i ≤ 2 ^ V.outputs.length) :
      i ≤ bitsToNat (evalCircuit V (y i)) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have bad : ¬ IsLocalOptSolution N V (y i) :=
        fun sol => h ⟨i, hi, len i, sol⟩
      rw [show y (i+1) = evalCircuit N (y i) from Function.iterate_succ_apply' _ _ _]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (lt_of_not_ge bad))
  have b := bound (evalCircuit V (y (2 ^ V.outputs.length)))
  rw [show (evalCircuit V (y (2 ^ V.outputs.length))).length = V.outputs.length by
    simp [evalCircuit]] at b
  exact (not_lt_of_ge (growth _ le_rfl)) b
