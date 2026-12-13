import OMAStatements.S_mo_325147
import Mathlib

-- Problem: mo-325147
-- Upstream: https://mathoverflow.net/questions/325147
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_325147.main := by
  constructor
  · intro n c v h
    by_contra! hbad
    have hs : (∑ i, c i) < ∑ _i : Fin n, (1 : ℕ) := by
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : i = v
        · subst i
          exact hbad.1.le
        · have := hbad.2 i hi
          omega
      · exact ⟨v, Finset.mem_univ _, hbad.1⟩
    simp at hs
    exact (Nat.not_lt_of_ge h) hs
  · intro n v
    refine ⟨fun i => if i ≠ v then 1 else 0, ?_, by simp, ?_⟩
    · rw [← Finset.sum_filter]
      rw [Finset.filter_ne']
      simp [Finset.card_erase_of_mem]
    · intro u
      by_cases h : u = v <;> simp [h]
