import OMAStatements.S_mo_350049
import Mathlib

-- Problem: mo-350049
-- Upstream: https://mathoverflow.net/questions/350049
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_350049.main := by
  intro F₁ F₂ _ _ _ _
  constructor
  · rintro ⟨e⟩
    classical
    have h := Fintype.card_congr e.toEquiv
    rw [Fintype.card_units, Fintype.card_units] at h
    have h₁ := Fintype.card_pos (α := F₁)
    have h₂ := Fintype.card_pos (α := F₂)
    exact ⟨FiniteField.ringEquivOfCardEq (by omega)⟩
  · rintro ⟨e⟩
    exact ⟨Units.mapEquiv e.toMulEquiv⟩
