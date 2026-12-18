import OMAStatements.S_mo_258916
import Mathlib

-- Problem: mo-258916
-- Upstream: https://mathoverflow.net/questions/258916
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_258916.main := by
  intro E _ c
  refine ⟨fun x => sub_sub_cancel _ _, fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← norm_neg, neg_sub]
