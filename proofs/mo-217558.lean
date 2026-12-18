import OMAStatements.S_mo_217558
import Mathlib

-- Problem: mo-217558
-- Upstream: https://mathoverflow.net/questions/217558
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_217558.main := by
  intro T B C u
  refine ⟨⟨fun hu A c hc => ⟨fun i x y => ?_, fun k i j e x => ?_⟩, fun h => ?_⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · show u i (c i _) = _
    rw [hc.1, hu.1]; rfl
  · show u j (c j _) = _
    rw [hc.2, hu.2]; rfl
  · exact h B (fun i x => x) ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
