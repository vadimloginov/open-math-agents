import OMAStatements.S_mo_154163
import Mathlib

-- Problem: mo-154163
-- Upstream: https://mathoverflow.net/questions/154163
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped RealInnerProductSpace
open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_154163.main := by
  intro H _ _ A v f T hT hs hn hv hd h0 he
  have ha : Continuous (fun t => A (v t)) := A.continuous.comp hv.continuous
  have hf : f = fun t => deriv v t - A (v t) := by
    funext t
    rw [he, add_sub_cancel_left]
  have hc : Continuous f := hf.symm ▸ hd.sub ha
  have hi : IntervalIntegrable (fun t => ‖deriv v t‖ ^ 2) volume 0 T := (hd.norm.pow 2).intervalIntegrable (μ := volume) 0 T
  have hj : IntervalIntegrable (fun t => ‖A (v t)‖ ^ 2) volume 0 T := (ha.norm.pow 2).intervalIntegrable (μ := volume) 0 T
  have hk : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume 0 T := (hc.norm.pow 2).intervalIntegrable (μ := volume) 0 T
  have henergy : (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 - (‖deriv v t‖ ^ 2 + ‖A (v t)‖ ^ 2)) =
      -⟪A (v T), v T⟫ - -⟪A (v 0), v 0⟫ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -⟪A (v t), v t⟫) _ (hk.sub (hi.add hj))
    intro t _
    have ht := (hv t).hasDerivAt
    have hu : HasDerivAt (fun s => A (v s)) (A (deriv v t)) t :=
      A.hasFDerivAt.comp_hasDerivAt t ht
    have hh := (hu.inner ℝ ht).neg
    rw [hs (deriv v t), real_inner_comm (deriv v t) (A (v t))] at hh
    rw [hf, norm_sub_sq_real]
    convert hh using 1
    · rfl
    ring
  rw [intervalIntegral.integral_sub hk (hi.add hj), intervalIntegral.integral_add hi hj,
    h0, map_zero, inner_zero_right] at henergy
  constructor
  · rw [inner_neg_left]
    linarith
  · have hx : 0 ≤ ∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
    have hy : 0 ≤ ∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy, henergy, hn (v T),
      sq_nonneg (Real.sqrt (∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2) - Real.sqrt (∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2) : ℝ)]
