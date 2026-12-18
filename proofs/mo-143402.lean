import OMAStatements.S_mo_143402
import Mathlib

-- Problem: mo-143402
-- Upstream: https://mathoverflow.net/questions/143402
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_143402.main := by
  intro V _ _ f
  refine ⟨fun v => ?_, fun C hC h => ?_⟩
  · rw [← Real.norm_eq_abs]; exact f.le_opNorm v
  · exact ContinuousLinearMap.opNorm_le_bound f hC (fun v => by rw [Real.norm_eq_abs]; exact h v)
