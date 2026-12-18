import OMAStatements.S_mo_220421
import Mathlib

-- Problem: mo-220421
-- Upstream: https://mathoverflow.net/questions/220421
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_220421.main := by
  refine ⟨fun n z => Matrix.det_vandermonde z, fun n z hz => ?_, ?_⟩
  · rw [Matrix.det_vandermonde_ne_zero_iff]; exact hz
  · intro G _ f hf g h
    have := hf g (h * g)
    rw [← this]; congr 1; group
