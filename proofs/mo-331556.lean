import OMAStatements.S_mo_331556
import Mathlib

-- Problem: mo-331556
-- Upstream: https://mathoverflow.net/questions/331556
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_331556.main := by
  intro E _ _ _ A B h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [NormedSpace.exp_zero]
  · intro t x
    simpa only [map_zero, add_zero] using!
      (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
  · intro s t x
    have hc : Commute A B := h
    exact DFunLike.congr_fun (((hc.smul_left t).smul_right s).exp.eq) x
