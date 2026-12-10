import OMAStatements.S_mo_286613
import Mathlib

-- Problem: mo-286613
-- Upstream: https://mathoverflow.net/questions/286613
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_286613.main := by
  intro m n a b h
  exact ⟨(Nat.chineseRemainder h a b).val, (Nat.chineseRemainder h a b).property⟩
