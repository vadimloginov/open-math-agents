import OMAStatements.S_mo_132059
import Mathlib

-- Problem: mo-132059
-- Upstream: https://mathoverflow.net/questions/132059
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_132059.main := by
  constructor
  · intro p hp n hn
    apply GaloisField.card
    exact hn
  · intro F hF hfin
    infer_instance
