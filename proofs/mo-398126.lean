import OMAStatements.S_mo_398126
import Mathlib

-- Problem: mo-398126
-- Upstream: https://mathoverflow.net/questions/398126
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_398126.main := by
  intro n hn M A hpos rescale p hcrit
  obtain ⟨ε, γ, hε, hγ, hscale⟩ := rescale p
  have heq : A ∘ γ =ᶠ[nhds (0 : ℝ)]
      (fun t : ℝ => Real.exp (-(n : ℝ) / 2 * t) * A p) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    exact hscale t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  have hd := (hcrit ε γ hε hγ).congr_of_eventuallyEq heq.symm
  have h := hd.unique ((((hasDerivAt_id' (0 : ℝ)).const_mul
    (-(n : ℝ) / 2)).exp).mul_const (A p))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hn
  have hp := hpos p
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at h
  exact (ne_of_lt (show -(n : ℝ) / 2 * A p < 0 from
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hn') (by norm_num)) hp)) h.symm
