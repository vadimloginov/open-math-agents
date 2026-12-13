import OMAStatements.S_mo_435668
import Mathlib

-- Problem: mo-435668
-- Upstream: https://mathoverflow.net/questions/435668
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_435668.main := by
  intro ma κ _ hk
  let : PartialOrder Empty := PartialOrder.lift (fun _ => (0 : ℕ)) (by
    intro x
    exact x.elim)
  obtain ⟨_, ⟨⟨p, _⟩, _⟩, _⟩ := ma Empty (fun A _ => Set.to_countable A)
    κ.out (by simpa using hk) (fun _ => Set.univ) (fun _ p => p.elim)
  exact p.elim
