import OMAStatements.S_mo_93151
import Mathlib

-- Problem: mo-93151
-- Upstream: https://mathoverflow.net/questions/93151
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_93151.main := by
  intro X _ _ f hf
  have hc : IsClosed {x : X | f x = x} := isClosed_eq hf continuous_id
  refine ⟨hc, fun _ => hc.isCompact, ?_⟩
  intro _ h
  exact hc.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr h)
