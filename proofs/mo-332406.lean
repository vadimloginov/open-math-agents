import OMAStatements.S_mo_332406
import Mathlib

-- Problem: mo-332406
-- Upstream: https://mathoverflow.net/questions/332406
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_332406.main := by
  intro E _ _ s t
  exact Set.subset_inter (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right)
