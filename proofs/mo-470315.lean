import OMAStatements.S_mo_470315
import Mathlib

-- Problem: mo-470315
-- Upstream: https://mathoverflow.net/questions/470315
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  refine ⟨{
    toFun := fun g => AddMonoidAlgebra.domCongr k k (DistribMulAction.toAddEquiv M g)
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp [mul_smul]
  }, fun g m r => ?_⟩
  exact AddMonoidAlgebra.domCongr_single (DistribMulAction.toAddEquiv M g) m r
