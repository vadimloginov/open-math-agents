import OMAStatements.S_mo_485648
import Mathlib

-- Problem: mo-485648
-- Upstream: https://mathoverflow.net/questions/485648
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_485648.main := by
  constructor
  · intro P _ C A hC hA
    exact inter_subsingleton_of_isChain_of_isAntichain hC hA
  · intro P _ k C hC cover A hA
    choose f hf using cover
    have hinj : Function.Injective (fun x : ↥A => f x.val) := by
      intro x y h
      change f x.val = f y.val at h
      apply Subtype.ext
      exact inter_subsingleton_of_isChain_of_isAntichain (hC (f y.val)) hA
        ⟨h ▸ hf x.val, x.property⟩ ⟨hf y.val, y.property⟩
    simpa using Fintype.card_le_of_injective _ hinj
