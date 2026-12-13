import OMAStatements.S_mo_229645
import Mathlib

-- Problem: mo-229645
-- Upstream: https://mathoverflow.net/questions/229645
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_229645.main := by
  intro S _ _ B H E anti signs
  have skew : ∀ φ ψ, B (H (E φ)) ψ + B φ (H (E ψ)) = 0 := by
    intro φ ψ
    have rev : E (H ψ) = -H (E ψ) := by
      have h : H (E ψ) = -E (H ψ) := DFunLike.congr_fun anti ψ
      rw [h, neg_neg]
    rcases signs with ⟨h, e⟩ | ⟨h, e⟩
    · rw [h, e, rev, map_neg, neg_add_cancel]
    · rw [h, e, neg_neg, rev, map_neg, neg_add_cancel]
  refine ⟨skew, ?_⟩
  intro D Dbar d gauss compat φ ψ
  rw [compat, gauss, gauss]
  simp only [map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, map_div₀, map_one, map_ofNat]
  linear_combination -(1 / 2 : ℂ) * skew φ ψ
