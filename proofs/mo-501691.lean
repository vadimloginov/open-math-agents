import OMAStatements.S_mo_501691
import Mathlib

-- Problem: mo-501691
-- Upstream: https://mathoverflow.net/questions/501691
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_501691.main := by
  intro A _ _ _ x hx
  exact ⟨summable_geometric_of_norm_lt_one hx, isUnit_one_sub_of_norm_lt_one hx,
    mul_neg_geom_series x hx, geom_series_mul_neg x hx⟩
