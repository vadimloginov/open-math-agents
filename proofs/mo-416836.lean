import OMAStatements.S_mo_416836
import Mathlib

-- Problem: mo-416836
-- Upstream: https://mathoverflow.net/questions/416836
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_416836.main := by
  intro n s
  exact Metric.isCompact_iff_isClosed_bounded
