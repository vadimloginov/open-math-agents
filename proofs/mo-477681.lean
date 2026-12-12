import OMAStatements.S_mo_477681
import Mathlib

-- Problem: mo-477681
-- Upstream: https://mathoverflow.net/questions/477681
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_477681.main := by
  intro F _ n
  let f : Matrix.GeneralLinearGroup (Fin n) F →* ℝ :=
    { toFun := fun g => ‖g.val.det‖
      map_one' := by simp
      map_mul' := by intros; simp [Matrix.det_mul, norm_mul] }
  let h : Matrix.GeneralLinearGroup (Fin n) F →* ℝˣ := f.toHomUnits
  refine ⟨h.ker, inferInstance, ?_⟩
  intro g
  change h g = 1 ↔ _
  exact Units.ext_iff
