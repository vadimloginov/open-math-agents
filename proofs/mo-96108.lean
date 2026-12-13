import OMAStatements.S_mo_96108
import Mathlib

-- Problem: mo-96108
-- Upstream: https://mathoverflow.net/questions/96108
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96108.main) := by
  intro h
  obtain ⟨U, hU, hn⟩ := h ℕ (pure 0) inferInstance
  exact hn 0 ((Filter.NeBot.le_pure_iff (f := (U : Filter ℕ)) inferInstance).mp hU)
