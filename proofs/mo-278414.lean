import OMAStatements.S_mo_278414
import Mathlib

-- Problem: mo-278414
-- Upstream: https://mathoverflow.net/questions/278414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278414.main) := by
  rintro ⟨recover, h⟩
  have hc : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h1 := h (1/2) (1/2) 1 ⟨2, 1, 0, by norm_num, by norm_num⟩ hc rfl
  have h2 := h (1/2) (1/2) 1 ⟨3, 1, 0, by norm_num, by norm_num⟩ hc rfl
  have := congrArg OMA.S_mo_278414.Roots.e₁ (h1.symm.trans h2)
  norm_num at this
