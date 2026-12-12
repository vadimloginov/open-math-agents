import OMAStatements.S_mo_394972
import Mathlib

-- Problem: mo-394972
-- Upstream: https://mathoverflow.net/questions/394972
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_394972.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact ⟨id, fun X hX => by simpa using hX⟩
  · rintro A B C ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨g ∘ f, fun X hX => ?_⟩
    simpa only [Set.image_image, Function.comp_def] using hg _ (hf X hX)
  · rintro A B ⟨f, hf⟩ hA
    unfold OMA.S_mo_394972.minCard
    apply le_csInf (hA.image _)
    rintro _ ⟨X, hX, rfl⟩
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨f '' X, hf X hX, rfl⟩)
      Cardinal.mk_image_le
