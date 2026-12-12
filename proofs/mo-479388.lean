import OMAStatements.S_mo_479388
import Mathlib

-- Problem: mo-479388
-- Upstream: https://mathoverflow.net/questions/479388
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_479388.main := by
  constructor
  · intro Ωs αs βs Ω α β dα dβ _ hβ hdα hdβ
    refine ⟨?_, ?_, ?_⟩
    · intro c
      refine ((hdα.const_mul c).add hdβ).congr' ?_
      filter_upwards with s
      ring
    · refine ((hdβ.const_mul α).add (hdα.mul hβ)).congr' ?_
      filter_upwards with s
      ring
    · intro c
      simp only [sub_self, zero_div]
      exact
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro αs h
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_summable_dist
    simpa only [Real.dist_eq] using h
