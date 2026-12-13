import OMAStatements.S_mo_481624
import Mathlib

-- Problem: mo-481624
-- Upstream: https://mathoverflow.net/questions/481624
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_481624.main := by
  constructor
  · intro c R M f n hR hf hM
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
      ⟨hf.mono Metric.ball_subset_closedBall,
        hf.continuousOn.mono (closure_minimal Metric.ball_subset_closedBall
          Metric.isClosed_closedBall)⟩ hM
  · intro U f g hU hf _ hconv n K hK hKU
    have hd (m : ℕ) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv m (f k)) U := by
      induction m with
      | zero => simpa using hf k
      | succ m ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv hU
    have hc (m : ℕ) : TendstoLocallyUniformlyOn (fun k => iteratedDeriv m (f k))
        (iteratedDeriv m g) Filter.atTop U := by
      induction m with
      | zero =>
        simp only [iteratedDeriv_zero]
        exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
          fun L hLU hL => hconv L hL hLU
      | succ m ih =>
        simp only [iteratedDeriv_succ]
        exact ih.deriv (Filter.Eventually.of_forall (hd m)) hU
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp (hc n) K hKU hK
