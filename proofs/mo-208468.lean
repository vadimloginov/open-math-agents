import OMAStatements.S_mo_208468
import Mathlib

-- Problem: mo-208468
-- Upstream: https://mathoverflow.net/questions/208468
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_208468

theorem OMA.solution : type_of% @OMA.S_mo_208468.main := by
  have formula : ∀ μ lam : Weight, IsDominantAlgebraic μ →
      IsCohomological μ lam → IsHolomorphicDS lam →
      lam = Weight.add μ rho ∧ blattnerParam lam = ⟨μ.w1 + 3, μ.w2 + 3⟩ := by
    rintro ⟨a, b⟩ ⟨x, y⟩ ⟨hab, hb⟩ ⟨_, ⟨s, u, v⟩, hw⟩ ⟨⟨_, hxy⟩, hy⟩
    simp only at hab hb hxy hy
    cases s <;> cases u <;> cases v <;>
      simp only [WeylC2.act, Weight.add, rho, blattnerParam, rhoNMinusRhoC,
        Weight.mk.injEq] at hw ⊢ <;> omega
  refine ⟨?_, formula, fun lam hc hh => formula ⟨0, 0⟩ lam ⟨le_rfl, le_rfl⟩ hc hh⟩
  intro μ hm
  have hd : IsDiscreteSeriesParam (Weight.add μ rho) := by
    simp only [IsDominantAlgebraic, IsDiscreteSeriesParam, IsRegularC2,
      Weight.add, rho] at hm ⊢
    omega
  refine ⟨Weight.add μ rho, ⟨⟨hd, ⟨false, false, false⟩, rfl⟩, hd, ?_⟩,
    fun lam h => (formula μ lam hm h.1 h.2).1⟩
  simpa [Weight.add, rho] using (show 0 < μ.w2 + 1 from by have := hm.2; omega)
