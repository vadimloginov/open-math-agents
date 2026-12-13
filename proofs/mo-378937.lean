import OMAStatements.S_mo_378937
import Mathlib

-- Problem: mo-378937
-- Upstream: https://mathoverflow.net/questions/378937
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_378937.main := by
  intro α _ μ p q hp hp2 hq f hf hg
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have a := (integrable_norm_rpow_iff hf.1 (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top).2 hf
  have b := (integrable_norm_rpow_iff hg.1 (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top).2 hg
  rw [ENNReal.toReal_ofReal hp0.le] at a
  rw [ENNReal.toReal_ofReal hq0.le] at b
  apply (memLp_two_iff_integrable_sq_norm hf.1).2
  apply (a.add b).mono' (hf.1.norm.pow 2)
  filter_upwards with x
  change ‖‖f x‖ ^ 2‖ ≤ ‖f x‖ ^ p + ‖f x‖ ^ q
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two]
  rcases le_total ‖f x‖ 1 with h | h
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h hp0.le hp2.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_le_rpow_of_exponent_le h hq.le)
