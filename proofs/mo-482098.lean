import OMAStatements.S_mo_482098
import Mathlib

-- Problem: mo-482098
-- Upstream: https://mathoverflow.net/questions/482098
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_482098.main := by
  constructor
  · intro R S M _ _ _ _ _ _ _
    refine ⟨⟨KaehlerDifferential.linearMapEquivDerivation R S⟩, ?_⟩
    intro d
    refine ⟨d.liftKaehlerDifferential, d.liftKaehlerDifferential_comp_D, ?_⟩
    intro f hf
    apply Derivation.liftKaehlerDifferential_unique
    rw [Derivation.liftKaehlerDifferential_comp]
    ext x
    exact hf x
  · intros
    infer_instance
