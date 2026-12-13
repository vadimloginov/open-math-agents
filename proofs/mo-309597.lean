import OMAStatements.S_mo_309597
import Mathlib

-- Problem: mo-309597
-- Upstream: https://mathoverflow.net/questions/309597
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_309597.main := by
  intro m k hm _ c a recEq
  let block (n : ℕ) (i : Fin k) := a (n + i.val)
  obtain ⟨x, y, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite block
  obtain ⟨u, v, huv, hblock⟩ : ∃ u v, u < v ∧ block u = block v := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, h, heq⟩
    · exact ⟨y, x, h, heq.symm⟩
  have same (d : ℕ) : a (u + d) = a (v + d) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd : d < k
      · exact congrFun hblock ⟨d, hd⟩
      rw [show u + d = u + (d - k) + k by omega,
          show v + d = v + (d - k) + k by omega, recEq, recEq]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_assoc, Nat.add_assoc v, ih (d - k + i.val) (by omega)]
  refine ⟨u, v - u, by omega, ?_⟩
  intro n hn
  rw [show n + (v - u) = v + (n - u) by omega, ← same, Nat.add_sub_of_le hn]
