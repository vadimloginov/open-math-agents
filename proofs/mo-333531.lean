import OMAStatements.S_mo_333531
import Mathlib

-- Problem: mo-333531
-- Upstream: https://mathoverflow.net/questions/333531
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_333531.main := by
  constructor
  · intro E _ _ x
    refine ⟨?_, ?_⟩
    · simpa only [two_smul ℝ, two_smul ℕ] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    · constructor
      · intro h
        have hx := congrArg (fun f : E →L[ℝ] ℝ => f x) h
        simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using hx
      · rintro rfl
        simp
  · intro M E _ _ _ _ μ μ' p h
    constructor
    · simpa only [two_smul ℝ, two_smul ℕ] using h.norm_sq
    · intro hp
      rw [h.norm_sq.fderiv, hp]
      simp
