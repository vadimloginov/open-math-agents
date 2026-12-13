import OMAStatements.S_mo_434704
import Mathlib

-- Problem: mo-434704
-- Upstream: https://mathoverflow.net/questions/434704
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_434704

theorem OMA.solution : type_of% @OMA.S_mo_434704.main := by
  intro R _ _ n hn
  have entry (k : ℕ) (hk : 0 < k) (i j : Fin n) :
      (subregularJordan R n ^ k) i j =
        if i.val + k = j.val ∧ j.val < n - 1 then 1 else 0 := by
    induction k generalizing i j with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 0
      · subst k
        simp [subregularJordan]
      rw [pow_succ, Matrix.mul_apply]
      by_cases hi : i.val + k < n - 1
      · let l : Fin n := ⟨i.val + k, by omega⟩
        rw [Finset.sum_eq_single l]
        · rw [ih (by omega), if_pos ⟨rfl, hi⟩, one_mul]
          simp [subregularJordan, l, Nat.add_assoc]
        · intro b _ hb
          rw [ih (by omega), if_neg (fun e => hb (Fin.ext e.1.symm)), zero_mul]
        · simp
      · rw [if_neg (by omega), Finset.sum_eq_zero]
        intro b _
        rw [ih (by omega), if_neg (by omega), zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [entry _ (by omega), if_neg (by omega), Matrix.zero_apply]
  · simp [Matrix.trace, Matrix.diag, subregularJordan]
  · intro hn3 he
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨n - 2, by omega⟩
    have e := entry (n - 2) (by omega) i j
    rw [he, Matrix.zero_apply, if_pos (by simp [i, j]; omega)] at e
    exact zero_ne_one e
