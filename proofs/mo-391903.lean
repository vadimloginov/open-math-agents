import OMAStatements.S_mo_391903
import Mathlib

-- Problem: mo-391903
-- Upstream: https://mathoverflow.net/questions/391903
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_391903

theorem OMA.solution : type_of% @OMA.S_mo_391903.main := by
  intro A _ x y
  have inner (z : A) :
      commLeftJMul x y z = (x * y - y * x) * z - z * (x * y - y * x) := by
    unfold commLeftJMul leftJMul jMul
    noncomm_ring
  refine ⟨inner, ?_⟩
  intro u v
  rw [inner, inner, inner]
  unfold jMul
  noncomm_ring
