import OMAStatements.S_mo_324999
import Mathlib

-- Problem: mo-324999
-- Upstream: https://mathoverflow.net/questions/324999
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_324999.main := by
  intro f _ hsym i hi
  have h := iteratedDeriv_comp_const_sub i f 2
  rw [show (fun z => f (2 - z)) = f from funext hsym] at h
  have heq : iteratedDeriv i f 1 = -iteratedDeriv i f 1 := by
    simpa only [hi.neg_one_pow, neg_one_smul, show (2 : ℝ) - 1 = 1 by norm_num] using
      congrFun h 1
  linarith
