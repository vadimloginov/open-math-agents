import OMAStatements.S_mo_323762
import Mathlib

-- Problem: mo-323762
-- Upstream: https://mathoverflow.net/questions/323762
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323762.main) := by
  rintro ⟨W, _, _, x, d, A, _, w, heq, hx, hd, hw⟩
  have hdx : d * x ∈ A w := by
    simpa only [add_zero] using SetLike.GradedMul.mul_mem hd hx
  have hxd : x * d ∈ A w := by
    simpa only [zero_add] using SetLike.GradedMul.mul_mem hx hd
  have h : (1 : W) ∈ A w := heq ▸ (A w).sub_mem hdx hxd
  exact hw (DirectSum.degree_eq_of_mem_mem A h SetLike.GradedOne.one_mem one_ne_zero)
