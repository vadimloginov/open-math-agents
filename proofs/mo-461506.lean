import OMAStatements.S_mo_461506
import Mathlib

-- Problem: mo-461506
-- Upstream: https://mathoverflow.net/questions/461506
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_461506.main := by
  intro R M _ _ _ e he
  have h : IsIdempotentElem (e : M →ₗ[R] M) := he
  refine ⟨(LinearMap.IsIdempotentElem.isCompl h), h.one_sub, (LinearMap.IsIdempotentElem.ker_eq_range_one_sub h).symm,
    (LinearMap.IsIdempotentElem.range_eq_ker_one_sub h).symm, fun x => ?_⟩
  obtain ⟨p, hp, hu⟩ := Submodule.existsUnique_add_of_isCompl_prod (LinearMap.IsIdempotentElem.isCompl h) x
  exact ⟨p, hp.symm, fun q hq => hu q hq.symm⟩
