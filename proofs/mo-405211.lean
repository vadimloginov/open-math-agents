import OMAStatements.S_mo_405211
import Mathlib

-- Problem: mo-405211
-- Upstream: https://mathoverflow.net/questions/405211
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_405211.main := by
  constructor
  · intro G A _ _ f t
    simp only [OMA.S_mo_405211.d2, OMA.S_mo_405211.d1, mul_assoc]
    abel
  · intro G A _ _ _ _ _ _
    constructor
    · intro f hf
      unfold OMA.S_mo_405211.d1
      fun_prop
    · intro c hc
      unfold OMA.S_mo_405211.d2
      fun_prop
