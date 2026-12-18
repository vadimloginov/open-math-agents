import OMAStatements.S_mo_140448
import Mathlib

-- Problem: mo-140448
-- Upstream: https://mathoverflow.net/questions/140448
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  classical
  refine ⟨⟨fun n b w => Finset.univ.filter (fun p => OMA.S_mo_140448.HasPassport b w p), ?_⟩, ?_, ?_⟩
  · intro n b w p
    simp
  · unfold OMA.S_mo_140448.HasPassport OMA.S_mo_140448.firstTree
    decide +kernel
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 4 6 * Equiv.swap 5 7, ?_, ?_⟩ <;>
      unfold OMA.S_mo_140448.firstTree <;> decide +kernel
