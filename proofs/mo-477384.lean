import OMAStatements.S_mo_477384
import Mathlib

-- Problem: mo-477384
-- Upstream: https://mathoverflow.net/questions/477384
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_477384.main := by
  intro P inst
  refine ⟨fun _ _ => inferInstance, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨h⟩ y
      exact leOfHom (h.to y)
    · intro h
      exact ⟨IsInitial.ofUniqueHom (fun y => homOfLE (h y))
        (fun _ _ => Subsingleton.elim _ _)⟩
  · intro x
    constructor
    · rintro ⟨h⟩ y
      exact leOfHom (h.from y)
    · intro h
      exact ⟨IsTerminal.ofUniqueHom (fun y => homOfLE (h y))
        (fun _ _ => Subsingleton.elim _ _)⟩
