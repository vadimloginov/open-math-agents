import OMAStatements.S_mo_457785
import Mathlib

-- Problem: mo-457785
-- Upstream: https://mathoverflow.net/questions/457785
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_457785.main := by
  intro k
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  rw [div_lt_one h2] at h1
  exact_mod_cast h1
