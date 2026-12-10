import OMAStatements.S_mo_416407
import Mathlib

-- Problem: mo-416407
-- Upstream: https://mathoverflow.net/questions/416407
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_416407.main := by
  intro α
  exact ⟨WellOrderingRel, inferInstance⟩
