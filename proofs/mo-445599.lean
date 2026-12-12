import OMAStatements.S_mo_445599
import Mathlib

-- Problem: mo-445599
-- Upstream: https://mathoverflow.net/questions/445599
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_445599.main := by
  intro _ W R Q d
  exfalso
  rcases Function.Embedding.total W Q with h | h <;> obtain ⟨f⟩ := h
  · obtain ⟨b, hb⟩ := d.bounded f (fun _ => True)
      (fun _ _ _ _ h => f.injective h)
    exact d.irr b (hb b trivial)
  · exact d.quotient.proper (d.quotient.thin f (fun _ => True)
      (fun _ _ _ _ h => f.injective h))
