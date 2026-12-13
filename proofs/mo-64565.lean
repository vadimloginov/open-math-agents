import OMAStatements.S_mo_64565
import Mathlib

-- Problem: mo-64565
-- Upstream: https://mathoverflow.net/questions/64565
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64565.main) := by
  intro h
  let S : ℕ → ℕ → AddSubgroup ℤ := fun i x => if x ≤ i then ⊤ else ⊥
  have hm : ∀ i j, i ≤ j → ∀ x, S i x ≤ S j x := by
    intro i j hij x
    by_cases hx : x ≤ i
    · simp [S, hx.trans hij]
    · simp [S, hx]
  have he : ∀ x (a : ℤ), ∃ i, a ∈ S i x := by
    intro x a
    exact ⟨x, by simp [S]⟩
  obtain ⟨i, hi⟩ := h ℕ (fun _ => ℤ) S hm he (fun _ => 1)
  simpa [S] using hi (i + 1)
