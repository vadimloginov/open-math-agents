import OMAStatements.S_mo_286949
import Mathlib

-- Problem: mo-286949
-- Upstream: https://mathoverflow.net/questions/286949
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_286949.main := by
  constructor
  · intro X _ U ι V
    exact inf_iSup_eq U V
  · intro X Y _ _ f hf
    let φ := Opens.comap (⟨f, hf⟩ : ContinuousMap X Y)
    exact ⟨φ, map_bot φ, map_top φ, map_inf φ, fun _ V => map_iSup φ V⟩
