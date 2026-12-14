import OMAStatements.S_mo_495931
import Mathlib

-- Problem: mo-495931
-- Upstream: https://mathoverflow.net/questions/495931
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_495931.main := by
  intro G _ _ _
  have preserves (f : G → G) (hf : Continuous f) (h1 : f 1 = 1) :
      Set.MapsTo f (connectedComponent 1) (connectedComponent 1) := by
    simpa only [h1] using hf.mapsTo_connectedComponent 1
  refine ⟨⟨?_⟩, isClosed_connectedComponent, ?_⟩
  · intro x hx g
    exact preserves (fun y => g * y * g⁻¹) (by fun_prop) (by simp) hx
  · intro φ hφ hi
    refine Set.Subset.antisymm (preserves φ hφ (map_one φ)).image_subset ?_
    intro x hx
    exact ⟨φ.symm x, preserves φ.symm hi (map_one φ.symm) hx, φ.apply_symm_apply x⟩
