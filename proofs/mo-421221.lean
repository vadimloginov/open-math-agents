import OMAStatements.S_mo_421221
import Mathlib

-- Problem: mo-421221
-- Upstream: https://mathoverflow.net/questions/421221
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_421221.main := by
  intro γ δ
  constructor
  · rintro h ⟨κ, hδ, hγ⟩
    exact (Cardinal.lt_ord.mp hδ).not_ge ((Cardinal.ord_le.mp hγ).trans h)
  · intro h
    exact le_of_not_gt fun hgt =>
      h ⟨γ.card, Cardinal.lt_ord.mpr hgt, Cardinal.ord_le.mpr le_rfl⟩
