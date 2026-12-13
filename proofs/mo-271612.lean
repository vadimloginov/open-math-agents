import OMAStatements.S_mo_271612
import Mathlib

-- Problem: mo-271612
-- Upstream: https://mathoverflow.net/questions/271612
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_271612.main := by
  intro K V₀ V₁ V₂ V₃ V₄ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₀ d₁ d₂ d₃
    hinj h₀ h₁ _ _ n₀ n₁ n₂ _ _
  have r₀ := d₀.finrank_range_add_finrank_ker
  have r₁ := d₁.finrank_range_add_finrank_ker
  have r₂ := d₂.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, h₀] at r₀
  rw [← h₁] at r₂
  omega
