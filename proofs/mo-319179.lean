import OMAStatements.S_mo_319179
import Mathlib

-- Problem: mo-319179
-- Upstream: https://mathoverflow.net/questions/319179
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_319179.main := by
  intro X R h A hA
  choose f hf using h
  let S : ℕ → Set X := Nat.rec A (fun _ s => s ∪ Set.image2 f s s)
  have hc : ∀ n, (S n).Countable := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih => exact ih.union (ih.image2 ih f)
  have hm : Monotone S := monotone_nat_of_le_succ fun _ _ hx => Or.inl hx
  refine ⟨⋃ n, S n, Set.countable_iUnion hc, Set.subset_iUnion S 0, ?_⟩
  intro x hx z hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
  refine ⟨f x z, Set.mem_iUnion.mpr ⟨max i j + 1, ?_⟩, hf x z⟩
  exact Or.inr ⟨x, hm (le_max_left i j) hi, z, hm (le_max_right i j) hj, rfl⟩
