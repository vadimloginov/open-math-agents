import OMAStatements.S_mo_323430
import Mathlib

-- Problem: mo-323430
-- Upstream: https://mathoverflow.net/questions/323430
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_323430.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro h
  have : Module.Finite ℤ (ℕ → ℤ) := Module.Finite.iff_addGroup_fg.mpr h
  have : Countable (ℕ → ℤ) := Finsupp.Countable.of_moduleFinite (R := ℤ) (M := ℕ → ℤ)
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℤ)
  obtain ⟨n, hn⟩ := hf (fun i => f i i + 1)
  have he : f n n = f n n + 1 := congrFun hn n
  omega
