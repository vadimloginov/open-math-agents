import OMAStatements.S_mo_473687
import Mathlib

-- Problem: mo-473687
-- Upstream: https://mathoverflow.net/questions/473687
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_473687

theorem OMA.solution : type_of% @OMA.S_mo_473687.main := by
  intro k H _ _ _ M N _ _ _ _ _ _ _ _
  refine ⟨⟨?_, ?_⟩, ⟨by simp, by simp⟩, ⟨?_, ?_⟩, ?_⟩
  · apply TensorProduct.ext'
    intro m n
    simp [tensorAct, Algebra.TensorProduct.one_def, modRep]
  · intro h g
    unfold tensorAct
    rw [Bialgebra.comul_mul]
    generalize Coalgebra.comul (R := k) h = x
    generalize Coalgebra.comul (R := k) g = y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, LinearMap.add_comp]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => rw [mul_add, map_add, map_add, hc, hd, LinearMap.comp_add]
      | tmul c d =>
        apply TensorProduct.ext'
        intro m n
        simp [Algebra.TensorProduct.tmul_mul_tmul, modRep, mul_smul]
  · ext f m
    simp [dualRep, modRep]
  · intro h g
    ext f m
    simp [dualRep, modRep, HopfAlgebra.antipode_mul_antidistrib, mul_smul]
  · intro h t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
    | tmul f m =>
      unfold tensorAct
      change _ = Coalgebra.counit (R := k) h * f m
      rw [← smul_eq_mul, ← map_smul, ← algebraMap_smul H,
        ← HopfAlgebra.mul_antipode_rTensor_comul_apply]
      generalize Coalgebra.comul (R := k) h = x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_smul, ha, hb]
      | tmul a b => simp [evalMap, dualRep, modRep, mul_smul]
