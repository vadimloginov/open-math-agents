import OMAStatements.S_mo_437651
import Mathlib

-- Problem: mo-437651
-- Upstream: https://mathoverflow.net/questions/437651
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_437651.main := by
  intro R _
  refine ⟨fun s => is_noetherian_subring_closure _ s.finite_toSet,
    fun _ _ => (Subring.closure_union _ _).symm, ?_⟩
  apply top_unique
  intro x _
  exact (le_iSup (fun s : Finset R => Subring.closure (s : Set R)) {x})
    (Subring.subset_closure (by simp))
