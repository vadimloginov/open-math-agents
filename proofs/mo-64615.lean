import OMAStatements.S_mo_64615
import Mathlib

-- Problem: mo-64615
-- Upstream: https://mathoverflow.net/questions/64615
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_64615.main := by
  intro K _ _ _ α β F ha hai hb hbi hf hfi
  let dual (e : K ≃* K) (h : Continuous e) (hi : Continuous e.symm) :
      MulAut (ContinuousMonoidHom K Circle) :=
    { toFun := fun χ => χ.comp ⟨e.toMonoidHom, h⟩
      invFun := fun χ => χ.comp ⟨e.symm.toMonoidHom, hi⟩
      left_inv := fun χ => ContinuousMonoidHom.ext fun k =>
        congrArg χ (e.apply_symm_apply k)
      right_inv := fun χ => ContinuousMonoidHom.ext fun k =>
        congrArg χ (e.symm_apply_apply k)
      map_mul' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl }
  refine ⟨dual α ha hai, dual β hb hbi, dual F hf hfi,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro h χ
  exact ContinuousMonoidHom.ext fun k => congrArg χ (h k)
