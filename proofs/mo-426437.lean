import OMAStatements.S_mo_426437
import Mathlib

-- Problem: mo-426437
-- Upstream: https://mathoverflow.net/questions/426437
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_426437

theorem OMA.solution : type_of% @OMA.S_mo_426437.main := by
  let : Countable ℚˣ := Function.Injective.countable (Units.val_injective (α := ℚ))
  have h := not_surjective_countable_uncountable (fun f : ℚˣ => (principal f).2)
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨g, hg⟩ := h
  refine ⟨0, g, 0, ?_, ?_⟩
  · intro e
    apply hg 1
    simp [principal, e]
  · rintro ⟨f, hf⟩
    apply hg f
    simpa using congrArg Prod.snd hf.symm
