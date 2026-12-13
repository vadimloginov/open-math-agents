import OMAStatements.S_mo_507073
import Mathlib

-- Problem: mo-507073
-- Upstream: https://mathoverflow.net/questions/507073
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_507073.main := by
  intro G _ H
  have core : H.normalCore.Normal ∧ H.normalCore ≤ H ∧
      ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore :=
    ⟨H.normalCore_normal, H.normalCore_le, fun _ _ h => Subgroup.normal_le_normalCore.mpr h⟩
  refine ⟨⟨H.normalCore, core, ?_⟩, core⟩
  intro L hL
  exact le_antisymm (core.2.2 L hL.1 hL.2.1) (hL.2.2 H.normalCore core.1 core.2.1)
