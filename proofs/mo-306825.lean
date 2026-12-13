import OMAStatements.S_mo_306825
import Mathlib

-- Problem: mo-306825
-- Upstream: https://mathoverflow.net/questions/306825
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306825.main) := by
  rintro ⟨u, _, h⟩
  unfold OMA.S_mo_306825.parallelGeodesicCurvature OMA.S_mo_306825.pseudosphereRadius at h
  have hd : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
    (hasDerivAt_id' u).neg.exp
  rw [hd.deriv, mul_neg_one, neg_neg, div_self (Real.exp_ne_zero _)] at h
  exact one_ne_zero h
