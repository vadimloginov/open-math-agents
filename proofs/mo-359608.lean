import OMAStatements.S_mo_359608
import Mathlib

-- Problem: mo-359608
-- Upstream: https://mathoverflow.net/questions/359608
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_359608.main := by
  intro k V _ _ _
  refine ⟨fun v => ExteriorAlgebra.ι_sq_zero v, ?_, ?_⟩
  · intro v w
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
  · intro n v σ
    simpa only [ExteriorAlgebra.ιMulti_apply, Function.comp_apply, Units.smul_def] using
      (ExteriorAlgebra.ιMulti k n).map_perm v σ
