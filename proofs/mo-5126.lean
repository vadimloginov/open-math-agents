import OMAStatements.S_mo_5126
import Mathlib

-- Problem: mo-5126
-- Upstream: https://mathoverflow.net/questions/5126
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


theorem OMA.solution : type_of% @OMA.S_mo_5126.main := by
  constructor
  · intro R _ V W _ _ _ _ A RA B RB w hA hB
    apply TensorProduct.ext'
    intro x y
    have hx : A (RA x) - w • RA x = x := DFunLike.congr_fun hA x
    have hy : B (RB y) + w • RB y = y := DFunLike.congr_fun hB y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    rw [sub_eq_iff_eq_add.mp hx, eq_sub_of_add_eq hy, TensorProduct.add_tmul,
      TensorProduct.tmul_sub, TensorProduct.smul_tmul]
    abel
  · intro a b c R ha hb
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z + b)⁻¹) (Metric.closedBall c R) := by
      apply (differentiableOn_id.add (differentiableOn_const b)).inv
      intro z hz h
      have he : z = -b := eq_neg_of_add_eq_zero_left h
      rw [Metric.mem_closedBall, dist_eq_norm, he] at hz
      exact hb.not_ge hz
    have ha' : a ∈ Metric.ball c R := by rwa [Metric.mem_ball, dist_eq_norm]
    exact (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul ha'
