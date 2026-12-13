import OMAStatements.S_mo_335036
import Mathlib

-- Problem: mo-335036
-- Upstream: https://mathoverflow.net/questions/335036
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_335036.main := by
  intro G inst
  have hc : IsClosed (OMA.S_mo_335036.charSet G) := by
    unfold OMA.S_mo_335036.charSet
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (continuous_apply (x + y))
          ((continuous_apply x).mul (continuous_apply y)))
  exact ⟨hc, hc.isCompact, isCompact_iff_compactSpace.mp hc.isCompact, inferInstance⟩
