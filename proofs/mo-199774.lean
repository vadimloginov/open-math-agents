import OMAStatements.S_mo_199774
import Mathlib

-- Problem: mo-199774
-- Upstream: https://mathoverflow.net/questions/199774
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_199774.main := by
  intro R V _ _ _ N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      OMA.S_mo_199774.diagAction, OMA.S_mo_199774.permAction, LinearEquiv.coe_coe,
      PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    <;> rfl
