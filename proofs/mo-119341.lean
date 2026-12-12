import OMAStatements.S_mo_119341
import Mathlib

-- Problem: mo-119341
-- Upstream: https://mathoverflow.net/questions/119341
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_119341.main := by
  intro k R M _ _ _ _ _ _ _
  refine ⟨⟨?_⟩, ⟨(KaehlerDifferential.linearMapEquivDerivation k R).symm⟩⟩
  refine
    { toFun := fun f => Derivation.mk' f.val (by
        intro a b
        have h := DFunLike.congr_fun (DFunLike.congr_fun (LinearMap.mem_ker.mp f.property) a) b
        change f.val (a * b) - a • f.val b - b • f.val a = 0 at h
        rw [sub_sub, sub_eq_zero] at h
        exact h)
      invFun := fun D => ⟨D.toLinearMap, by
        apply LinearMap.mem_ker.mpr
        ext a b
        change D (a * b) - a • D b - b • D a = 0
        rw [sub_sub, sub_eq_zero, D.leibniz]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
